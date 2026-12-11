\\ Reproduce the 3-adic regulator and verify the points and reduction characters.
E = ellinit([1,-1,0,-79,289]);
P = [[6,-5],[4,3],[5,-2],[8,-15]];
check(condition, description) = {
  if(!condition, print("Check failed: ",description); quit(2));
};

check(E.disc==468892 && ellap(E,3)==-3 && ellcard(E,3)==7, "supersingular reduction");
check((ellap(E,5)^2-4*5)%3==2 && valuation(E.disc,117223)==1 && valuation(E.c4,117223)==0, "irreducibility and transvection");
check(ellglobalred(E)[3]==2 && elltors(E)[1]==1, "Tamagawa product and torsion");

f1 = y^3-3*y+1;
f2 = subst(f1,y,y^3-3*y);
coordinates = [ [6,-5], [4,3], [5,-2], [8,-15], [-2+2*y+2*y^2, 21-10*y^2], [-1-2*y-2*y^2, 19+10*y-6*y^2], [2-2*y, 17-8*y-10*y^2], [1+2*y+3*y^2, 17-15*y-11*y^2] ];
E1=ellinit(E[1..5],nfinit(f1));
for(i=1,8, check(ellisoncurve(E1,apply(c->Mod(c,f1),coordinates[i])), "point over cubic field"));
P2 = [y^8-y^7-10*y^6+6*y^5+30*y^4-9*y^3-22*y^2+3*y-5, -8*y^8-7*y^7+61*y^6+47*y^5-145*y^4-89*y^3+113*y^2+42*y-17];
E2=ellinit(E[1..5],nfinit(f2));
check(ellisoncurve(E2,apply(c->Mod(c,f2),P2)), "point over degree-nine field");
check(poldegree(P2[1])==8, "point outside the cubic subfield");
check(matsize(factormod(f2,53))[1]==9 && matsize(factormod(f2,269))[1]==9, "split primes over degree-nine field");
check(ellcard(E,53)==64 && ellcard(E,269)==287 && gcd(64,287)==1 && 287%53 && 64%269, "trivial torsion over degree-nine field");

cubicRows = [ [17,7,24,[1,2,1,1,2,2,1,0]], [17,13,24,[1,2,1,1,2,0,2,2]], [17,14,24,[1,2,1,1,1,2,1,2]], [89,48,96,[1,2,0,1,0,2,2,2]], [197,34,210,[1,0,1,0,0,1,1,0]], [197,169,210,[1,0,1,0,2,2,0,0]], [197,191,210,[1,0,1,0,0,2,0,0]], [251,56,246,[1,2,2,2,0,1,1,1]] ];
baseRows = [ [17,7,24,[1,2,1,1]], [23,0,30,[1,0,2,2]], [41,0,51,[1,2,2,0]], [43,0,48,[0,0,1,1]] ];
characters(rows, points, cubic) = {
  for(i=1,#rows,
    my(q=rows[i][1], t=rows[i][2], card=rows[i][3], Q=ellinit(E[1..5],q));
    check(isprime(q) && E.disc%q && ellcard(Q)==card && valuation(card,3)==1,
          "good residue prime and its point count");
    if(cubic, check(subst(f1,y,t)%q==0, "root defining residue map"));
    my(images=apply(pt->ellmul(Q,apply(c->Mod(subst(c,y,t),q),pt),card/3),points));
    my(generator=0);
    for(j=1,#points, if(images[j]!=[0], generator=images[j]; break));
    check(generator!=0 && ellmul(Q,generator,3)==[0], "nonzero cyclic order-three generator");
    check(images==apply(k->ellmul(Q,generator,k),rows[i][4]), "reduction character row");
  );
  my(n=#rows, M=matrix(#rows,#rows,i,j,rows[i][4][j]));
  check(matdet(M)%3==2, "reduction-character determinant");
};
characters(baseRows,P,0);
characters(cubicRows,coordinates,1);
print("Verified twelve reduction rows, the extra points and the split-prime torsion bound.");

low=ellpadicregulator(E,3,10,P);
high=ellpadicregulator(E,3,14,P);
check(low==high && apply(u->valuation(u,3),high)==[6,6], "regulator at two precisions");
FG=ellpadicheightmatrix(E,3,14,P);
F=ellpadicfrobenius(E,3,14);
A=matdet(FG[1]); B=matdet(FG[1]+FG[2]);
C=(B-A)/F[2,1];
check(high==[A-F[1,1]*C,C], "reconstruction of the vector regulator");
residues(M)=vector(4,i,vector(4,j,lift(M[i,j]/3)%81));
print(residues(FG[1]));
print(residues(FG[2]));
check([lift(A/3^4)%81,lift(B/3^4)%81,lift(F[2,1]/3)%3,lift(F[1,1])%3]==[36,9,2,0], "Gram determinant and Frobenius residues");
check(apply(u->lift(u/3^6)%3,high)==[1,1], "leading regulator vector");
print("Verified the supersingular regulator: 3^6 times (1,1) modulo 3^7.");
quit;
