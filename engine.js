(function(G){
const BUF=625000,T=1000/60,PIPE=41.4,BURST=0.0112,OV=56,EFRATE=1250,EFBKT=15000,WD=100,SVC=8e-5;
const QUANT={af:3000,be:2000};
const BFD={std:{i:50,m:3,so:50},fast:{i:10,m:3,so:20}};
const LINKS={fib1000:{rtt:20.1,j:0.2},fib2800:{rtt:47.5,j:0.2},sat:{rtt:591,j:1}};
const PROP={fib1000:5,g5:5,fib2800:14,sat:5};
const K5=Math.pow(27.4/30.8,2),TH5=30.8*30.8/27.4;

function gauss(){let u=0,v=0;while(!u)u=Math.random();while(!v)v=Math.random();return Math.sqrt(-2*Math.log(u))*Math.cos(2*Math.PI*v)}
function gammaS(k){if(k<1)return gammaS(k+1)*Math.pow(Math.random(),1/k);const d=k-1/3,c=1/Math.sqrt(9*d);for(;;){let x,v;do{x=gauss();v=1+c*x}while(v<=0);v=v*v*v;const u=Math.random();if(u<1-0.0331*x*x*x*x)return d*v;if(Math.log(u)<0.5*x*x+d*(1-v+Math.log(v)))return d*v}}
const expo=m=>-Math.log(1-Math.random())*m;

class G5{constructor(){this.s=new Map()}
  v(k){let x=this.s.get(k);if(x===undefined){x=(5+gammaS(K5)*TH5)/2;this.s.set(k,x);if(this.s.size>600)for(const key of this.s.keys())if(key<k-300)this.s.delete(key)}return x}
  at(t){const k=Math.floor(t/20),f=t/20-k;return this.v(k)*(1-f)+this.v(k+1)*f}}

class Q{constructor(){this.a=[];this.h=0;this.bytes=0;this.k={cmd:0,vid:0,pacs:0,atk:0}}
  get n(){return this.a.length-this.h}
  push(p){this.a.push(p);this.bytes+=p.s;this.k[p.k]+=p.s}
  peek(){return this.a[this.h]}
  pop(){const p=this.a[this.h++];this.bytes-=p.s;this.k[p.k]-=p.s;if(this.h>4096&&this.h*2>this.a.length){this.a=this.a.slice(this.h);this.h=0}return p}
  all(){return this.a.slice(this.h)}}

function newPort(t){return{q:{f:new Q(),ef:new Q(),af:new Q(),be:new Q()},cur:null,busy:0,def:{af:0,be:0},turn:'af',fresh:false,tok:EFBKT,tokT:t}}

class Sim{
  constructor(t){this.p={link:'fib1000',pacs:false,queue:'fifo',red:'none',bfd:'std',atk:false,trust:false,ipsec:false};this.reset(t||0)}
  reset(t){this.t=t;this.ports={A:newPort(t),B:newPort(t)};this.nc=Math.ceil(t);this.fi=Math.ceil(t/T);this.np=t;this.na=[t,t];
    this.g5={f:new G5(),b:new G5()};this.lastArr={cmd:0,vid:0};this.frames=new Map();this.cmdLog=[];this.frameLog=[];this.cmdArr=[];this.ip=0;this.lastRx=0;
    this.cut=null;this.robot={armed:false,safe:false,holdT:0};this.vis=[];this.cnt={pacs:0,pacsD:0,atk:0,atkD:0,pol:0,cmdCut:0};this.gap=0;this.gapT=-1e9;this.sc={cmd:0,pacs:0,atk:0}}
  set(k,v,now){const old=this.p[k];if(old===v)return;this.p[k]=v;
    if(k==='link')this.reset(now);
    else if(k==='queue')this.requeue();
    else if(k==='pacs'&&v)this.np=now;
    else if(k==='atk'&&v)this.na=[now,now];
    else if(k==='bfd'&&this.cut)this.schedSwitch()}
  requeue(){for(const P of Object.values(this.ports)){const all=[];for(const q of Object.values(P.q))all.push(...q.all());all.sort((a,b)=>a.t-b.t);P.q={f:new Q(),ef:new Q(),af:new Q(),be:new Q()};for(const p of all)P.q[this.qname(p)].push(p)}}
  cls(p){return p.k==='atk'&&this.p.trust?'be':p.c}
  qname(p){return this.p.queue==='fifo'?'f':this.cls(p)}
  doCut(now){if(this.cut)return;this.cnt.cmdCut=0;this.cut={t:now,ph:Math.random()};this.schedSwitch()}
  schedSwitch(){const b=BFD[this.p.bfd],t=this.cut.t,ph=this.cut.ph*b.i;const lastRx=t-(((t-ph)%b.i)+b.i)%b.i;this.cut.det=lastRx+b.m*b.i;this.cut.sw=this.cut.det+b.so}
  repair(){this.cut=null}
  canResume(now){return this.robot.safe&&!(this.cut&&this.p.red==='none')&&now-this.lastRx<20&&!(this.p.red==='standby'&&this.cut&&now<this.cut.sw+300)}
  reengage(now){if(this.canResume(now))this.robot.safe=false}
  backup(){return this.p.link==='g5'?'fib1000':'g5'}
  ow(type,dir,t){if(type==='g5')return PROP[this.p.link]+this.g5[dir].at(t);const L=LINKS[type];return L.rtt/2+gauss()*L.j}
  path(dir,t){const up=!(this.cut&&t>=this.cut.t),pr=this.p.link,bk=this.backup();
    const d1=up?this.ow(pr,dir,t):null;
    if(this.p.red==='none')return d1==null?null:{d:d1,via:'p'};
    if(this.p.red==='dup'){const d2=this.ow(bk,dir,t);return d1==null||d2<d1?{d:d2,via:'b'}:{d:d1,via:'p'}}
    if(up)return{d:d1,via:'p'};
    if(t<this.cut.sw)return null;
    return{d:this.ow(bk,dir,t),via:'b'}}
  enq(P,p,t){const c=this.cls(p);
    if(this.p.queue==='llq'&&c==='ef'){P.tok=Math.min(EFBKT,P.tok+(t-P.tokT)*EFRATE);P.tokT=t;if(P.tok<p.s){this.cnt.pol++;this.lose(p,t,'q');return}P.tok-=p.s}
    const q=P.q[this.qname(p)];if(q.bytes+p.s>BUF){this.lose(p,t,'q');return}q.push(p)}
  pick(P){const q=P.q;if(this.p.queue==='fifo')return q.f.n?q.f.pop():null;
    if(q.ef.n)return q.ef.pop();
    if(!q.af.n&&!q.be.n)return null;
    for(let g=0;g<8;g++){const nm=P.turn,qx=q[nm],o=nm==='af'?'be':'af';
      if(!qx.n){P.def[nm]=0;P.turn=o;P.fresh=false;continue}
      if(!P.fresh){P.def[nm]+=QUANT[nm];P.fresh=true}
      if(qx.peek().s<=P.def[nm]){P.def[nm]-=qx.peek().s;return qx.pop()}
      P.turn=o;P.fresh=false}
    return(q.af.n?q.af:q.be).pop()}
  next(P,t){const p=this.pick(P);if(p){P.cur=p;P.busy=t+p.s*SVC}}
  run(P,arr,t1,dir){for(const p of arr){while(P.cur&&P.busy<=p.t){const d=P.cur,td=P.busy;P.cur=null;this.dep(d,td,dir);this.next(P,td)}this.enq(P,p,p.t);if(!P.cur)this.next(P,p.t)}
    while(P.cur&&P.busy<=t1){const d=P.cur,td=P.busy;P.cur=null;this.dep(d,td,dir);this.next(P,td)}}
  dep(p,td,dir){const r=this.path(dir,td);if(!r){this.lose(p,td,'cut');return}
    let arr=td+r.d;
    if(p.k==='cmd'||p.k==='vid'){arr=Math.max(arr,this.lastArr[p.k]+0.001);this.lastArr[p.k]=arr}
    if(p.k==='cmd'){this.cmdLog.push({t:p.t,lat:arr-p.t});this.cmdArr.push(arr);if(++this.sc.cmd%200===0)this.vis.push({k:'cmd',fate:'ok',via:r.via,t:p.t})}
    else if(p.k==='vid'){const f=this.frames.get(p.f);if(f){f.done++;f.via=r.via;if(arr>f.last)f.last=arr;this.chk(f)}}
    else if(p.k==='pacs'){this.cnt.pacs++;if(++this.sc.pacs%600===0)this.vis.push({k:'pacs',fate:'ok',via:r.via,t:p.t})}
    else{this.cnt.atk++;if(++this.sc.atk%900===0)this.vis.push({k:'atk',fate:'ok',via:r.via,t:p.t,d:p.d})}}
  lose(p,t,why){if(p.k==='cmd'){if(why==='cut')this.cnt.cmdCut++;this.cmdLog.push({t:p.t,lat:-1});if(++this.sc.cmd%200===0)this.vis.push({k:'cmd',fate:why,t:p.t})}
    else if(p.k==='vid'){const f=this.frames.get(p.f);if(f){f.lost++;if(why==='cut')f.cutL=true;this.chk(f)}}
    else if(p.k==='pacs'){this.cnt.pacs++;this.cnt.pacsD++;if(++this.sc.pacs%600===0)this.vis.push({k:'pacs',fate:why,t:p.t})}
    else{this.cnt.atk++;this.cnt.atkD++;if(++this.sc.atk%900===0)this.vis.push({k:'atk',fate:why,t:p.t,d:p.d})}}
  chk(f){if(f.fin||f.done+f.lost<f.tot)return;f.fin=true;f.ready=f.lost<f.tot?f.last+PIPE:null;
    this.frameLog.push({t:f.t0,lost:f.lost/f.tot,lat:f.lost<f.tot?f.last-f.t0:null});
    if(f.n%8===0)this.vis.push({k:'vid',fate:f.lost?(f.cutL?'cut':'q'):'ok',via:f.via,t:f.t0})}
  gen(t1){const A=[],B=[],ov=this.p.ipsec?OV:0;
    while(this.nc<t1){A.push({k:'cmd',c:'ef',s:200+ov,t:this.nc,d:'f'});this.nc+=1}
    while(this.fi*T<t1){const t0=this.fi*T,n=this.fi;this.frames.set(n,{n,t0,tot:60,done:0,lost:0,last:0,fin:false,via:'p'});
      for(let j=0;j<60;j++)B.push({k:'vid',c:'af',s:(j<59?1400:733)+ov,t:t0+j*BURST,f:n,d:'b'});this.fi++}
    if(this.p.pacs){while(this.np<t1){B.push({k:'pacs',c:'be',s:1500,t:this.np,d:'b'});this.np+=expo(0.15)}}else this.np=t1;
    if(this.p.atk){const L=[A,B];for(let i=0;i<2;i++)while(this.na[i]<t1){L[i].push({k:'atk',c:'ef',s:1500,t:this.na[i],d:i?'b':'f'});this.na[i]+=expo(0.08)}}else this.na=[t1,t1];
    A.sort((a,b)=>a.t-b.t);B.sort((a,b)=>a.t-b.t);return[A,B]}
  step(now){if(now-this.t>300){const p=this.p,cut=this.cut;this.reset(now);this.p=p;this.cut=cut;return}
    if(now<=this.t)return;
    const[A,B]=this.gen(now);this.run(this.ports.A,A,now,'f');this.run(this.ports.B,B,now,'b');this.t=now;
    const a=this.cmdArr;while(this.ip<a.length&&a[this.ip]<=now){const g=a[this.ip]-this.lastRx;if(this.lastRx>0&&g>30){this.gap=g;this.gapT=now;if(g>WD&&!this.robot.safe){this.robot.safe=true;this.robot.holdT=now}}this.lastRx=a[this.ip];this.ip++}
    if(this.ip>5000){a.splice(0,this.ip);this.ip=0}
    const R=this.robot;if(this.lastRx>0)R.armed=true;
    if(R.armed&&now-this.lastRx>WD){if(!R.safe)R.holdT=now;R.safe=true}
    const lim=now-2000;if(this.cmdLog.length>4000){let i=0;while(i<this.cmdLog.length&&this.cmdLog[i].t<lim)i++;this.cmdLog.splice(0,i)}
    if(this.frameLog.length>300){let i=0;while(i<this.frameLog.length&&this.frameLog[i].t<lim)i++;this.frameLog.splice(0,i)}
    if(this.frames.size>400)for(const[k,f]of this.frames)if(f.t0<now-4000)this.frames.delete(k)}
  stats(now,win){win=win||1000;const lo=now-win;const c=this.cmdLog.filter(e=>e.t>=lo),fr=this.frameLog.filter(e=>e.t>=lo);
    const med=v=>{if(!v.length)return null;v=v.slice().sort((a,b)=>a-b);return v[Math.floor(v.length/2)]};
    const p99=v=>{if(!v.length)return null;v=v.slice().sort((a,b)=>a-b);return v[Math.min(v.length-1,Math.floor(v.length*.99))]};
    const cl=c.filter(e=>e.lat>=0).map(e=>e.lat),fl=fr.filter(e=>e.lat!=null).map(e=>e.lat);
    const cm=med(cl),fm=med(fl);
    return{cmdMed:cm,cmdP99:p99(cl),vidMed:fm,vidP99:p99(fl),loop:cm!=null&&fm!=null?cm+fm+PIPE:null,
      cmdLoss:c.length?1-cl.length/c.length:0,vidLoss:fr.length?fr.reduce((x,e)=>x+e.lost,0)/fr.length:0,frameBad:fr.length?fr.filter(e=>e.lost>0).length/fr.length:0,
      robot:this.cut&&this.p.red==='none'?'stop':this.robot.safe?'safe':'ok',phase:this.phase(now),
      gap:now-this.gapT<6000?this.gap:null,cmdCut:this.cnt.cmdCut,pacsLoss:this.cnt.pacs?this.cnt.pacsD/this.cnt.pacs:0,atkLoss:this.cnt.atk?this.cnt.atkD/this.cnt.atk:0}}
  phase(now){if(!this.cut)return'none';if(this.p.red==='none')return'down';if(this.p.red==='dup')return'dup';return now<this.cut.sw?'switching':'switched'}
  queues(){const out={};for(const[n,P]of Object.entries(this.ports)){const q=P.q;
    out[n]=this.p.queue==='fifo'?[{id:'f',b:q.f.bytes,k:q.f.k}]:[{id:'ef',b:q.ef.bytes,k:q.ef.k},{id:'af',b:q.af.bytes,k:q.af.k},{id:'be',b:q.be.bytes,k:q.be.k}]}
    return out}
  frame(n){return this.frames.get(n)}
}
G.TeleSim={Sim,T,PIPE,BUF,WD};
if(typeof module!=='undefined')module.exports=G.TeleSim;
})(typeof window!=='undefined'?window:globalThis);
