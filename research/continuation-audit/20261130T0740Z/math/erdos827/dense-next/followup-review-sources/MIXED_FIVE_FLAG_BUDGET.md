# Charging four-cycle flags to mixed five-sets gives K >= 55

## Result and dependencies

Every GP37 configuration satisfies the new joint counting inequality

    B <= 8x + 3V/8,                                                    (1)

where B is the actual ordered double-common-neighbor count, x=d22 is the
number of two-pair four-sets, and V is the exact mixed-five slack in the
shadow identity 5H=2U+V. From the ordinary retained budgets it follows
that any GP37 set with no rainbow five has **K >= 55**. This argument uses
no seven-point enumeration or Lean certificate.

The proof uses the original graph/fan bridge, the rectangular-hyperbola
equation in round2/h1/GEOMETRIC_FLAG_CAP.md, distinct conics intersecting
in at most four points, the exact shadow identity in round2/h1/PACKING_RESIDUAL.md,
and the elementary g<=20H bound in SHADOW_AND_K54.md. All these are
ordinary mathematical arguments. No checker result is claimed for (1).

## 1. A five-set with one antipodal pair has exactly three bad faces

Normalize a nondegenerate rectangular hyperbola by a similarity to xy=1.
On the curve use the parameter p(t)=(t,1/t), t nonzero. As in section 1
of SEVEN_ON_A_HYPERBOLA.md, with U,V,x positive squared point parameters,

    4R^2(U,V,x)=UVx+1/(UVx)+U+1/U+V+1/V+x+1/x.

For fixed first two coordinates, replacing x by y changes this by

    (UV+1)(y-x)(1-1/(UVxy)).                                         (2)

Take five points on the conic with exactly one antipodal pair. Their
parameters are t,-t,u,v,w, with |t|,|u|,|v|,|w| all distinct. The three
four-faces containing both t and -t have a repeated circumradius:
replace t by -t while retaining the other two vertices of such a face.
If their absolute product |tuvw| were one, one of tuvw and -tuvw would
equal +1. The four distinct corresponding points would be concyclic:
the monic polynomial having these parameters as roots has constant term
one and reads z^4+A z^3+C z^2+B z+1. On division by z^2 this gives the
circle equation x^2+y^2+A x+B y+C=0, impossible in GP. Hence |tuvw|!=1.
On each face missing one of t,-t, equation (2) precludes all repeated
radii: the replacement squared parameters differ and the product of the
four squared parameters differs from one. Exactly three faces are bad.
This five-set has weight four in V.

## 2. Count these five-sets on each contributing ring conic

For each distinct conic h assigned to a fan four-cycle ring let s=|X∩h|
and p be the number of complete antipodal pairs among those s points.
Let q_h count the distinct contributing rings assigned to h. The previous
ordinary fan geometry gives

    q_h <= choose(p,2),       sum_h q_h <= x,
    B <= sum_h 4(s-4) q_h.

Write M_h for the number of five-sets from section 1 on h. Choose the sole
antipodal pair in p ways. Among the remaining s-2 points choose three
that contain no antipodal pair. A forbidden triple contains a uniquely
determined complete pair and one of s-4 other points. Thus

    M_h = p [choose(s-2,3) - (p-1)(s-4)].                           (3)

A single five-set cannot lie on two distinct assigned conics: two
distinct nondegenerate rectangular hyperbolas share at most four
points. Thus this is a disjoint charge to V and

    4 sum_h M_h <= V.                                                  (4)

## 3. A uniform coefficient

For s<=6, the contribution 4(s-4)q_h is already at most 8q_h.
For s>=7, formula (3) gives M_h>0. The ratio

    (s-6)choose(p,2)/M_h
      = (s-6)(p-1) / [2(choose(s-2,3)-(p-1)(s-4))]

increases with p, so use p=floor(s/2). If s=2p with p>=4, the three
further points must use three of p-1 other pairs with independent signs.
Then M_h/p=8 choose(p-1,3), and the ratio is 3/[4(p-2)]<=3/8.

If s=2p+1 with p>=3, there is also one singleton. Here M_h/p =
8 choose(p-1,3)+4 choose(p-1,2), and the ratio is

    3(2p-5) / [4(p-2)(2p-3)].

At p=3 this is 1/4. For p>=4, (2p-5)/(2p-3)<1 and p-2>=2,
so again the ratio is at most 3/8. Therefore on every h,

    4(s-4)q_h <= 8q_h+(3/8)4M_h.

Sum and apply (4) to prove (1). This coefficient proof is valid for all
finite conic sizes in GP, with the weight convention for V above.

## 4. Consequence for the original 37-point counts

Insert (1) into the actual no-rainbow budget from CONIC_INCIDENCE.md:

    864K >= 46620 + F + 19delta + 50x + 226y + 2H - B
         >= 46620 + F + 19delta + 42x + 226y + (4/5)U + V/40.      (5)

The last equality of coefficients uses 2H=(4/5)U+(2/5)V. All the
remaining terms are nonnegative. As 53*864=45792<46620, K>=54 already
follows without any finite order certificate.

If K=54, 54*864-46620=36, so 42x<=36 and x=0. Every fan four-cycle
ring is a two-pair four-set, hence B=0. The ordinary shadow bound (1)
of SHADOW_AND_K54.md gives 20H>=46620-4d=1332+2delta+4x+20y>=1332,
so H>=67. The original retained budget now implies

    46656 = 54*864 >= 46620+2H >= 46754,

a contradiction. Thus **K >= 55**. At K=55 equation (5) in particular
gives x<=21. The proof genuinely uses the exact V term and does not
assert the false unconditional inequality B<=8x. The 37-point theorem
and the remaining full H1 core have not been proved.

## 5. Further necessary conditions at K=55

The following boundary consequences also use the separate seven-parameter
finite certificate through the 18-point conic theorem. Formula (5) gives
x<=21. An assigned conic with 17 or 18 points would have at most nine
distinct magnitudes, because ten magnitudes allow at most 16 points.
It would therefore have at least eight antipodal pairs. Every two of
these yield a distinct GP parallelogram, regardless of whether it has
a four-cycle apex. All GP parallelograms are counted in x. This would
give x>=choose(8,2)=28, impossible. Consequently every assigned conic
has s<=16, and B<=48x.

Combining this with g<=20H and (3) of SHADOW_AND_K54.md gives

    F + (96/5)delta + 228y + (12/5)x <= 3834/5.

Indeed 55*864-46620=900 and 2H>=133.2+0.2delta+0.4x+2y.
Therefore F<=766, delta<=38 (even), and y<=3. At most fourteen
dense pairs are partial and at least 41 are saturated. At least 647
chords reach the exact collision cap. Since there are 37 apices, the
sum of the numbers of saturated radii in excess of one per nonempty
apex is at least four. No impossibility of K=55 follows here.
