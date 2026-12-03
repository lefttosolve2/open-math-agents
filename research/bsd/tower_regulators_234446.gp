\\ Verify the rank-fourteen basis at 3 and both finite-layer height regulators.
default(seriesprecision, 335);
E = ellinit([1,-1,0,-79,289]);
fg = ellformaldifferential(E,329,x);
Ls = truncate(intformal(-1/x-fg[1]*(intformal(fg[2])+1/2)) + O(x^324));
l3(value,prec) = log(value*(1+O(3^prec)));
die(desc) = { print("FAILED ",desc); quit(2); };

rational_height(P, prec) = {
  my(Q=ellmul(E,P,14),t=-Q[1]/Q[2]);
  ((l3(denominator(Q[1]),prec)-2*l3(t,prec))-2*subst(Ls,x,t*(1+O(3^prec))))/14^2;
};
test = [6,-5]; a=rational_height(test,24); b=ellpadicheight(E,3,14,test)[1];
print([a,b]);
if(a!=b,die("rational normalization"));

field_height(nf,Q,prec) = {
  if(Q==[0], return(O(3^prec)));
  my(t=-Q[1]/Q[2],dK=poldegree(nf.pol),nt=if(type(t)=="t_POLMOD",norm(t),t^dK),d=1/idealnorm(nf,idealadd(nf,1,Q[1])));
  if(valuation(nt,3)<=0,die("formal parameter norm"));
  my(st=subst(Ls,x,t*(1+O(3^prec))), val=if(type(st)=="t_POLMOD",trace(st),dK*st));
  (l3(d,prec)-2*l3(nt,prec)-2*val)/14^2 + O(3^25);
};
gram(nf, points,prec) = {
  my(Enf=ellinit(E[1..5],nf), Q=apply(pt->ellmul(Enf,pt,14),points), r=#points);
  my(diags=apply(pt->field_height(nf,pt,prec),Q));
  my(H=matrix(r,r,i,j,0));
  for(i=1,r,H[i,i]=diags[i];for(j=1,i-1,H[i,j]=H[j,i]=(field_height(nf,elladd(Enf,Q[i],Q[j]),prec)-diags[i]-diags[j])/2));
  my(R=matdet(H), residue=matrix(r,r,i,j,lift(H[i,j]) % 3^25));
  my(powers=apply(x->valuation(x,3),matsnf(residue)));
  if(vecmax(powers)>=25 || vecsum(powers)!=valuation(R,3),die("Smith valuation"));
  print([r,valuation(R,3),padicprec(R,3),powers]);
  print(residue);
  H;
};
p1=y^3-3*y+1; p2=subst(p1,y,y^3-3*y);
cubic_pts = [[6,-5],[4,3],[5,-2],[8,-15],[-2+2*y+2*y^2,21-10*y^2],[-1-2*y-2*y^2,19+10*y-6*y^2],[2-2*y,17-8*y-10*y^2],[1+2*y+3*y^2,17-15*y-11*y^2]];
ninth_pt = [y^8-y^7-10*y^6+6*y^5+30*y^4-9*y^3-22*y^2+3*y-5,-8*y^8-7*y^7+61*y^6+47*y^5-145*y^4-89*y^3+113*y^2+42*y-17];
cubic_basis=apply(pt->apply(c->Mod(c,p1),pt),cubic_pts);
nf1=nfinit(p1); nf2=nfinit(p2);
if(nf1.index!=1 || nf2.index!=1,die("integral power bases"));
H1=gram(nf1,cubic_basis,40);
if(valuation(matdet(H1),3)!=16,die("cubic regulator valuation"));
if(H1[1,1]!=3*b,die("height scaling Q to K1"));
r0=Mod(y,p2);
new_roots=vector(6,j,r0); for(i=2,6, r0=r0^4-4*r0^2+2;new_roots[i]=r0);
ninth_basis = concat(apply(pt->apply(c->Mod(subst(c,y,y^3-3*y),p2),pt),cubic_pts),apply(t->apply(c->subst(c,y,t),ninth_pt),new_roots));
rows = [[379,22,390,[1,0,1,1,0,0,2,0,2,2,0,0,2,2]],[379,23,390,[1,0,1,1,0,0,2,0,2,0,1,2,2,0]],[379,85,390,[1,0,1,1,2,0,0,0,2,2,2,0,1,2]],[379,103,390,[1,0,1,1,1,1,1,2,2,2,0,1,2,2]],[379,128,390,[1,0,1,1,1,1,1,2,1,2,2,0,0,2]],[379,148,390,[1,0,1,1,1,1,1,2,0,0,2,2,2,0]],[379,299,390,[1,0,1,1,2,0,0,0,0,1,2,2,0,0]],[379,334,390,[1,0,1,1,0,0,2,0,0,2,2,2,0,1]],[379,374,390,[1,0,1,1,2,0,0,0,2,0,0,2,2,2]],[433,68,444,[1,2,1,1,0,0,0,1,2,2,0,0,1,0]],[433,76,444,[1,2,1,1,2,1,0,2,2,1,2,2,0,0]],[433,239,444,[1,2,1,1,0,0,1,1,1,2,2,0,0,1]],[487,17,492,[1,0,0,0,0,1,1,0,0,1,0,1,1,2]],[701,86,696,[0,1,0,2,2,1,1,1,2,1,0,1,2,0]]];

verify_ninth_basis() = {
  my(EK=ellinit(E[1..5],nf2),N=#ninth_basis);
  for(i=1,N,if(!ellisoncurve(EK,ninth_basis[i]),die("exact point on E")));
  for(i=1,#rows,
    my(q=rows[i][1], t=rows[i][2], c=rows[i][3], e=ellinit(E[1..5],q), images);
    if(!isprime(q) || E.disc%q==0 || ellcard(e)!=c || valuation(c,3)!=1 || subst(p2,y,t)%q,
      die("split reduction place"));
    images=apply(P->ellmul(e,apply(z->Mod(subst(lift(z),y,t),q),P),c/3),ninth_basis);
    my(g=0); for(j=1,N,if(images[j]!=[0],g=images[j];break));
    if(g==0 || ellmul(e,g,3)!=[0] || images!=apply(a->ellmul(e,g,a),rows[i][4]),
      die("reduction character row"));
  );
  if(matdet(matrix(N,N,i,j,rows[i][4][j]))%3!=1,die("3-saturation"));
  print("Verified fourteen independent reduction characters in the degree-nine layer.");
};
verify_ninth_basis();
H2=gram(nf2,ninth_basis,40);
if(valuation(matdet(H2),3)!=43,die("ninth regulator valuation"));
if(H2[1,1]!=9*b || H2[5,5]!=3*H1[5,5],die("height scaling K1 to K2"));
print("Verified the finite-layer regulator valuations 16 and 43.");
quit;
