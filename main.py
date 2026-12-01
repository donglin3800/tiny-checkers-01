import json,os,urllib.request as u
U=os.environ["MAKEFUN_ENV_URL"]
F=lambda s:(s&3)*2+(s>>2&1)
R=lambda s:s>>2
S=lambda n:(ord(n[1])-49)*4+((ord(n[0])-97)>>1)
ST=[];JU=[]
D=((1,-1),(1,1),(-1,-1),(-1,1));MN=[];KG=[]
for q in range(32):
 r=R(q);f=F(q)
 ST.append(tuple((r+a)*4+((f+b)>>1)if 0<=r+a<8 and 0<=f+b<8 else -1 for a,b in D))
 JU.append(tuple((r+2*a)*4+((f+2*b)>>1)if 0<=r+2*a<8 and 0<=f+2*b<8 else -1 for a,b in D))
 MN.append((0,0,2,4,7,11,16,0)[r]+3*(2<=r<=5 and 2<=f<=5)-(f in(0,7))+8*(r==0 and f in(2,6))+4*(r==0 and f==4))
 KG.append(3*(min(f,7-f)+min(r,7-r))-6)
M=1e5;T={};G=[0];N=[0];L=[9000]
A=Exception
def jm(fr,sq,kg,ds,oc,th,cp,cr,out):
 an=False
 for d in ds:
  ld=JU[sq][d]
  if ld<0 or oc>>ld&1:continue
  md=ST[sq][d]
  if not th>>md&1:continue
  an=True;t=cp|(1<<md)
  if not kg and R(ld)==cr:out.append((fr,ld,t))
  else:jm(fr,ld,kg,ds,oc&~(1<<md),th&~(1<<md),t,cr,out)
 if not an and cp:out.append((fr,sq,cp))
def gen(bm,bk,wm,wk,sd):
 if sd==0:us,them,kn,ds,cr=bm|bk,wm|wk,bk,(0,1),7
 else:us,them,kn,ds,cr=wm|wk,bm|bk,wk,(2,3),0
 oc=us|them;out=[];q=[];m=us
 while m:
  b=m&-m;sq=b.bit_length()-1;m^=b
  kg=kn>>sq&1
  jm(sq,sq,kg,(0,1,2,3)if kg else ds,oc^b,them,0,cr,out)
  for d in((0,1,2,3)if kg else ds):
   to=ST[sq][d]
   if to>=0 and not oc>>to&1:q.append((sq,to,0))
 if out:return out[::2*sd-1],1
 return q[::2*sd-1],0
def ev(bm,bk,wm,wk):
 mt=0;ps=0;m=bm
 while m:
  b=m&-m;sq=b.bit_length()-1;m^=b
  if bk>>sq&1:mt+=130;ps+=KG[sq]
  else:mt+=100;ps+=MN[sq]
 m=wm
 while m:
  b=m&-m;sq=b.bit_length()-1;m^=b
  if wk>>sq&1:mt-=130;ps-=KG[31-sq]
  else:mt-=100;ps-=MN[31-sq]
 return mt,ps,(bm|bk|wm|wk).bit_count()
def ap(bm,bk,wm,wk,sd,mv,mt,ps,n):
 f,t,cp=mv
 if sd==0:
  nb=bm&~(1<<f)|(1<<t);nw=wm&~cp;bk2=bk&~cp&~(1<<f);wk2=wk&~cp;vk=wk;sg=1
  if bk>>f&1:ps+=KG[t]-KG[f]
  elif R(t)==7:mt+=30;ps+=KG[t]-MN[f]
  else:ps+=MN[t]-MN[f]
  if bk>>f&1 or R(t)==7:bk2|=1<<t
 else:
  nb=bm&~cp;nw=wm&~(1<<f)|(1<<t);wk2=wk&~cp&~(1<<f);bk2=bk&~cp;vk=bk;sg=-1
  if wk>>f&1:ps+=KG[31-f]-KG[31-t]
  elif R(t)==0:mt-=30;ps+=MN[31-f]-KG[31-t]
  else:ps+=MN[31-f]-MN[31-t]
  if wk>>f&1 or R(t)==0:wk2|=1<<t
 c=cp
 while c:
  b=c&-c;sq=b.bit_length()-1;c^=b;n-=1;j=31-sq if sd==0 else sq
  if vk>>sq&1:mt+=sg*130;ps+=sg*KG[j]
  else:mt+=sg*100;ps+=sg*MN[j]
 return nb,bk2,nw,wk2,1-sd,mt,ps,n
def od(mv,tt):
 if tt>=0:
  for i,m in enumerate(mv):
   if m[0]*32+m[1]==tt:mv.insert(0,mv.pop(i));break
def sr(bm,bk,wm,wk,sd,qu,dp,al,be,pl,mt,ps,n):
 N[0]+=1
 if N[0]>=L[0]:raise A
 if qu>=40:return 0
 mv,cp=gen(bm,bk,wm,wk,sd)
 if not mv:return -M+pl
 if dp<=0 and not cp:
  v=mt+ps+mt*(24-n)//96
  return v if sd==0 else -v
 k=(bm,bk,wm,wk,sd,dp);tt=T.get(k,-1)
 od(mv,tt)
 bst=-M-1;b0=mv[0]
 for m in mv:
  nb,nk,nw,g,ns,mt2,ps2,n2=ap(bm,bk,wm,wk,sd,m,mt,ps,n)
  v=-sr(nb,nk,nw,g,ns,0 if m[2] else qu+1,dp-1,-be,-al,pl+1,mt2,ps2,n2)
  if v>bst:bst=v;b0=m
  if v>al:
   al=v
   if al>=be:
    break
 T[k]=b0[0]*32+b0[1]
 if pl==0:G[0]=b0
 return bst
def choose(pos,legal):
 if len(legal)==1:return legal[0]
 s,d,q=pos.split();bm=bk=wm=wk=0
 for i,ch in enumerate(s):
  if ch=='b':bm|=1<<i
  elif ch=='B':bk|=1<<i
  elif ch=='w':wm|=1<<i
  elif ch=='W':wk|=1<<i
 sd=0 if d=='b' else 1;qu=int(q);rt={}
 for m in legal:
  p=tuple(S(m[i:i+2])for i in range(0,len(m),2));c=0
  for x,y in zip(p,p[1:]):
   if abs(R(y)-R(x))==2:c|=1<<((R(x)+R(y))//2*4+((F(x)+F(y))//2>>1))
  rt[(p[0],p[-1],c)]=m
 mt,ps,n=ev(bm,bk,wm,wk)
 L[0]=4000+(24-n)*400
 if qu>=20:L[0]//=2
 dp=1
 try:
  while dp<=12:
   N[0]=0;sr(bm,bk,wm,wk,sd,qu,dp,-M,M+1,0,mt,ps,n);dp+=1
 except A:pass
 return rt[G[0]]
def post(p,bo):
 try:
  with u.urlopen(u.Request(U+p,data=json.dumps(bo).encode())) as x:return json.load(x)
 except Exception:return{"status":"error"}
g=post("/game",{})
while g.get("status")!="done":
 while g.get("status")=="your_move":
  lm=g["legal_moves"]
  try:mv=choose(g["position"],lm)
  except Exception:mv=lm[0]
  h=post("/move",{"game":g["game"],"move":mv})
  if h.get("status")=="error":h=post("/move",{"game":g["game"],"move":lm[0]})
  g=h
 g=post("/game",{})
