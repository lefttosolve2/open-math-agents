\\ Exact cyclotomic regulator residues at seven ordinary primes of 234446.a1.
\\ Running this file prints a JSON-compatible integer matrix per prime.
E = ellinit([1,-1,0,-79,289]);
P = [[6,-5],[4,3],[5,-2],[8,-15]];
fail(msg) = { printf("Error: %s\n", msg); quit(2); };

certificate(p) = {
  my(low=ellpadicregulator(E,p,8,P), high=ellpadicregulator(E,p,12,P));
  if(valuation(low,p) >= padicprec(low,p) || low != high, fail("regulator precision"));
  my(FG=ellpadicheightmatrix(E,p,12,P));
  my(H=FG[1]-ellpadics2(E,p,12)*FG[2]);
  if(matdet(H) != high, fail("Gram determinant"));
  my(e=vecmin(concat(apply(col->apply(x->valuation(x,p),col),Vec(H)))));
  my(B=H/p^e, v=valuation(high,p)-4*e, k=v+1);
  if(v<0, fail("integral Gram determinant"));
  if(vecmin(concat(apply(col->apply(x->padicprec(x,p),col),Vec(B)))) < k,
    fail("Gram matrix precision"));
  my(rows=vector(4,i,vector(4,j,lift(B[i,j]) % p^k)));
  my(W=matrix(4,4,i,j,rows[i][j]));
  if(valuation(matdet(W),p)!=v, fail("Gram determinant residue"));
  [p,ellap(E,p),ellcard(E,p),e,k,rows,valuation(high,p)];
};
ordinaryPrimes=[5,7,11,13,17,19,23];
print(apply(certificate,ordinaryPrimes));
quit;
