\\ Second, PARI-based check of a certificate line (env CERT=file). Unconditional: uses only qfb arithmetic + proven primality.
{
my(L=readstr(getenv("CERT")));
for(t=1,#L, if(#L[t]==0 || Vec(L[t])[1]=="#", next);
  my(f=strsplit(L[t],"|"), l=eval(f[1]), r=eval(f[2]), D=eval(f[3]), Del=-D);
  my(fa=factor(D)); 
  print("D factors: ", fa, "  isprime proofs: ", vector(#fa~,i,isprime(fa[i,1])));
  print("isfundamental(-D) = ", isfundamental(Del));
  my(G=vector(r,i, my(v=eval(strsplit(f[3+i],","))); Qfb(v[1],v[2],v[3])));
  my(I=qfbred(Qfb(1, Del%2, (Del%2-Del)/4)));
  for(i=1,r, my(w=Vec(G[i])); if(w[1]<=0 || w[2]^2-4*w[1]*w[3]!=Del || content(w)!=1, error("bad form ",i));
     if(qfbred(G[i])==I, error("principal ",i)); if(qfbred(G[i]^l)!=I, error("order ",i)));
  my(S=Map()); mapput(S, I, 1); my(lst=[I]);
  for(i=1,r, my(nl=List()); foreach(lst, s, my(x=s); for(e=1,l-1, x=qfbred(x*G[i]); if(mapisdefined(S,x), error("dependent at ",i)); mapput(S,x,1); listput(nl,x))); lst=concat(lst, Vec(nl)));
  print("line ",t,": l=",l," r=",r," PASS, subgroup size ", #lst, " = ", l,"^",r);
);
}
quit;
