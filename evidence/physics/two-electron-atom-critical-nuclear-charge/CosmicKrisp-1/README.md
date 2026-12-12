# Direct spectral enclosure of the two-electron critical charge

## Provenance and redistribution

The original five-block trial and gradient evaluator are due to cdev9. This package uses the original basis as a starting point and changes the trial data by refitting and extending it. It includes a separately developed strong-residual verifier. The upstream Apache License 2.0 is reproduced below. [Pinned original trial](https://github.com/cdev9/open-math-agents/blob/47d618b7863765695c18eb7b848c5a7569e54de1/evidence/physics/two-electron-atom-critical-nuclear-charge/cdev9-1/run.py)

Applicable upstream notice retained from the source repository

> Left to Solve (https://lefttosolve.com)
> Copyright 2026 Guillaume Baud and the Left to Solve contributors.

The base integrals below cover the polynomial-exponential part of each trial. The compact logarithmic terms in the frozen witness are included by the directed finite-support calculation in the final section.

The certified interval is [0.911028224077254579898033736296, 0.911028224077255714912614962023].

## Physical exclusion and strict binding

Work in atomic units on the entire spatial Hilbert space for two electrons and a fixed point nucleus. Let u be their separation, r and s their nuclear distances, T the kinetic energy, and V=1/u. Unitary dilation by the nuclear charge Z takes the physical threshold-shifted Hamiltonian, after division by Z², to A+(1/Z−1)V where A=T−1/r−1/s+1/u+1/2. The lowest breakup channel has scaled energy −1/2 by HVZ. Each Coulomb potential maps H¹ to L² by three-dimensional Hardy, also in a translated electron coordinate. The operator domain is H² by Kato–Rellich, and the form domain is H¹. Hill proves that there is exactly one spatial state below the lowest hydride threshold, including both exchange sectors and all angular momenta. Thus the form a of A has negative index one. [Hill, J. Math. Phys. 18, 2316 (1977)](https://doi.org/10.1063/1.523241)

For a trial ψ let N=∫|ψ|²/u, M=a[ψ]<0, Q=∫u|Aψ|². For f in H¹ set h=f−ψ a(ψ,f)/M (conjugate-linear first argument). Then a(ψ,h)=0. If a[h]<0 the span of ψ and h would be negative definite. Consequently
$$
a[f]\ge -|\langle A\psi,f\rangle|^2/(-M)
\ge -Q\,\langle f,Vf\rangle/(-M).
$$
Here the second inequality is weighted Cauchy–Schwarz. The shifted form is nonnegative for every f whenever 1/Z−1≥Q/(−M), including equality. At the other end, the trial itself gives strict negativity whenever M+(1/Z−1)N<0. This is the full-space variational criterion for binding below the one-electron threshold. The two statements enclose the infimum of strictly binding charges in the claimed closed interval. A different trial may be used for each endpoint.

## Evaluation in original trial coordinates

In the c=0 specialization the data are sums of exchange-symmetrized monomials r^i s^j u^k exp(−ar−bs) in physical coordinates, with rational a,b>0 and rational coefficients. For each rate pair enumerate total degree n in increasing order, k from zero through n and i from zero through n−k; j=n−k−i. At a=b retain i≤j. Add each primitive and its exchange, including both when identical. All coefficients are embedded. Positive exponents control infinity with any polynomial factor. Each distance has locally bounded first derivatives and second weak derivatives bounded by a constant times its inverse. Such inverse distances are locally square integrable in their three transverse coordinates also at triple collision. Bounded first derivatives have vanishing flux on shrinking transverse spheres. Thus these finite trials are in H² with finite weighted residual.

Let z be the positive rational dilation specified with the trial, kept fixed during each test. On the input coordinates define P=T−z/r−z/s+z/u+z²/2, Np=∫|ψ|²/u, Mp=⟨ψ,Pψ⟩ and Qp=∫u|Pψ|². Under the unitary coordinate change x=z r (for both vector coordinates), the three scaled integrals are Np/z, Mp/z², Qp/z³. Their common angular normalization may be dropped. The program uses −Mp/(z Np) for the variational displacement and Qp/(−z Mp) for the exclusion displacement. At the printed upper b it proves Mp+z(1/b−1)Np<0 for the appropriate trial in these coordinates. In the original physical coordinates at b the explicit trial is (b/z)^3 ψ((b/z)r₁,(b/z)r₂). This supplies a strictly binding witness at the actual rational endpoint.

For the c=0 specialization write L=rsu exp(ar+bs) P[p exp(−ar−bs)], a polynomial. With D_r=∂r−a, D_s=∂s−b and D_u=∂u, its expression is
$$
\begin{split}
L={}&-rsu(D_r^2+D_s^2+2D_u^2)p/2
-suD_rp-ruD_sp-2rsD_up\\
&-s(r^2+u^2-s^2)D_rD_up/2-r(s^2+u^2-r^2)D_sD_up/2\\
&+[-z(r+s)u+zrs+z^2rsu/2]p .
\end{split}
$$
The radial Laplacian and the cosine law for the two mixed derivatives give this identity. The angular reduction supplies the same measure 8π²rsu dr ds du throughout. For a pair with combined nuclear rates A,B, the kernel integrates monomials r^i s^j u^k /(rs) exp(−Ar−Bs) on |r−s|≤u≤r+s. The three numerator polynomials for this kernel are (rs)² p_i p_j, rs p_i L_j, and L_i L_j. All their exponents are nonnegative. Symmetry of P justifies doubling off-diagonal pairs for the mixed form.

An alternative derivation for $C=0$ folds the triangle at $r=s$. On $r\ge s$ put $s=rv$. Integrating over $u$ produces the difference of $(1+v)^{k+1}$ and $(1-v)^{k+1}$. With $n=i+j+k$, this half contributes $\frac{2}{k+1}\sum_{m\ {\rm odd}}\binom{k+1}{m}G[n,j+m-1]$, for $1\le m\le k+1$. Add the reflected half with $A,B$ and $i,j$ interchanged. The folded table is
$$
G[n,h]=n!\int_0^1 v^h(A+Bv)^{-n-1}dv,\quad 0\le h\le n.
$$
G[0,0]=log((A+B)/A)/B. Integration by parts yields B G[n,h]=−(n−1)!/(A+B)^n plus (n−1)!/A^n when h=0, or h G[n−1,h−1] when h>0. This includes the full unequal-rate and equal-rate cases.

The submitted program uses the full-triangle recurrence below for all exponential blocks, including $C=0$. The symbol $G[n,h]$ above belongs to the folded derivation. The compact-support calculation later uses $G(v)=\sqrt{1+v^2}$ as an angular change of variables.

The original five-set trial coefficients are credited to cdev9, distributed with the Apache 2.0 repository license, in the public critical-charge contribution at revision 47d618b7863765695c18eb7b848c5a7569e54de1. Any refitted coefficients in the package are identified by filename above their data in run.py. The direct generalized variational formulation for helium has prior art in Sergeev and Kais. [Original trial](https://github.com/cdev9/open-math-agents/tree/47d618b7863765695c18eb7b848c5a7569e54de1) · [Sergeev and Kais (1999)](https://doi.org/10.1088/0305-4470/32/39/312)

## The integral returned by `Moments.moment`

For a product of two exponential blocks, let $(A,B,C)=(a+a',b+b',c+c')$ be the **combined** rates in $e^{-Ar-Bs-Cu}$. A three-field input block has $c=0$. A four-field block uses its specified $c$ and replaces $D_u$ above by $\partial_u-c$, including in the mixed derivatives. Each block has positive pair sums. Thus its exponent dominates a positive multiple of $r+s$ on the triangle and the same domain and decay arguments apply.

Let $T=\{r,s\ge0,\ |r-s|\le u\le r+s\}$. With nonnegative integral numerator indices $(i,j,k)$ the scalar moment is

$$
m_{ijk}(A,B,C)=\int_T \frac{r^i s^j u^k}{rs}\,e^{-Ar-Bs-Cu}\,dr\,ds\,du .
$$

The API call `Moments(A,B,C).moment(256**2*i + 256*j + k)` returns integer bounds $(l,h)$ with $l/10^{180}\le m_{ijk}\le h/10^{180}$. Thus $(1,1,0)$ is the flat exponential and $(2,2,0)$ inserts $rs$. Either nuclear index may vanish, giving a single inverse radius. The unused case $i=j=0$ is rejected. The packed keys add without carries at the frozen degrees.

To see how this measure enters the physics, orient the first electron in $4\pi$ solid angle and integrate the azimuth of the second in $2\pi$. The remaining variable is their mutual angle $\theta$, with $u^2=r^2+s^2-2rs\cos\theta$. Hence $|d\cos\theta|=u\,du/(rs)$ and $d^3x_1\,d^3x_2=8\pi^2rsu\,dr\,ds\,du$ for rotational scalars. The certificate omits the common positive $8\pi^2$ throughout. If $p_i$ is a shell polynomial and $L_i=rsu\,e^{ar+bs+cu}P[p_i e^{-ar-bs-cu}]$, the numerator contracted against $e^{-Ar-Bs-Cu}dr\,ds\,du/(rs)$ is

| Moment in input coordinates | Numerator | Shift of the product's powers in `all_moments` |
|---|---|---|
| $N_p=\int \lvert\psi\rvert^2/u$ | $(rs)^2p_i p_j$ | $(2,2,0)$ |
| $M_p=\langle\psi,P\psi\rangle$ | $rs\,p_i L_j$ | $(1,1,0)$ |
| $Q_p=\int u\lvert P\psi\rvert^2$ | $L_i L_j$ | $(0,0,0)$ |

Each action monomial carries $r$ or $s$, so the last row also needs at most one inverse radius. Self-adjointness gives equal integrated off-diagonal orientations for $M_p$. The compact correction uses the same angular normalization and adds its mixed and diagonal terms as described below.

### Generating function and recurrence

Set $x=(r+s-u)/2,\ y=(r+u-s)/2,\ w=(s+u-r)/2$. These variables fill the positive octant once, with $r=x+y,\ s=x+w,\ u=y+w$ and $|d(r,s,u)/d(x,y,w)|=2$. Write $S=A+B,\ D=A+C,\ E=B+C$. The convergence conditions are precisely $S,D,E>0$. The flat generating integral is

$$
G(A,B,C)=m_{110}=\int_T e^{-Ar-Bs-Cu}\,dr\,ds\,du
=2\int_{[0,\infty)^3}e^{-Sx-Dy-Ew}\,dx\,dy\,dw=\frac{2}{SDE}.
$$

Replacing $(A,B,C)$ with $(A-X,B-Y,C-Z)$ multiplies the integrand by $e^{Xr+Ys+Zu}$. Positive pair sums give exponential domination in a neighborhood of zero. For $i,j\ge1$, the coefficient of $X^{i-1}Y^{j-1}Z^k$ in the shifted $G$, multiplied by $(i-1)!(j-1)!k!$, equals $m_{ijk}$. Equivalently, apply $(-\partial_A)^{i-1}(-\partial_B)^{j-1}(-\partial_C)^k$ to $G$ with no further factorial.

The functions `one`, `two` and `three` successively divide the constant series $1$ by $S-X-Y$, $D-X-Z$ and $E-Y-Z$. For example, if $(S-X-Y)H=F$, then $S\,H_{pqt}=F_{pqt}+H_{p-1,q,t}+H_{p,q-1,t}$, with out-of-range coefficients zero. The other two divisions use their respective variable pairs. `moment` restores the Jacobian $2$ and the factorials after the third division.

For $i=0,j\ge1$, integrate $G$ in its first rate from $A$ to infinity. Tonelli's theorem gives $e^{-Ar}/r$ inside the triangle integral. The resulting generating function for the remaining powers of $s,u$ is

$$
\frac{2}{E-Y-Z}\,\frac{\log(S-Y)-\log(D-Z)}{B-C-Y+Z}.
$$

For $B\ne C$ the numerator has constant $\log(S/D)$ and nonconstant coefficients $-1/(pS^p)$ on the $Y$ axis and $1/(qD^q)$ on the $Z$ axis. Matching coefficients after division by $B-C-Y+Z$ gives `ell`, then division by $E-Y-Z$ with numerator $2\,\texttt{ell}$ gives `val`. At $B=C$ the log divided difference has coefficient $1/[(p+q+1)S^{p+q+1}]$ at $Y^pZ^q$ by the difference-of-powers identity. Multiply the final coefficient by $(j-1)!k!$. Exchanging $(A,i)$ with $(B,j)$ handles $j=0$. The program rounds each division outward, reversing endpoints for negative divisors or multipliers. Logarithms use the positive atanh series with a bounded remainder.

### Closed-form checks

At the explicit combined rates $(A,B,C)=(1,1,0)$, integrating $u$ first gives its interval length $2\min(r,s)$. Write $\min(r,s)=\int_0^\infty {\bf1}_{t\le r}{\bf1}_{t\le s}\,dt$. The following checks use only one-dimensional exponential integrals.

| Indices | Full-triangle integral after integrating $r,s$ | Exact value |
|---|---|---|
| $(1,1,0)$ | $2\int_0^\infty e^{-2t}\,dt$ | $1$ |
| $(2,1,0)$ | $2\int_0^\infty (1+t)e^{-2t}\,dt$ | $3/2$ |
| $(2,2,0)$ | $2\int_0^\infty (1+t)^2e^{-2t}\,dt$ | $5/2$ |

The plain $rs$ integral at these rates is the third row. Restricting it to $r>s$ gives $5/4$ by exchange symmetry. There are two different derivatives here. With $D,E$ fixed, differentiating $2/(SDE)$ in $S$ alone gives $-G/S=-1/2$ and inserts $-x$. Varying the original rate $A$ changes both $S$ and $D$, inserts $-(x+y)=-r$, and gives $\partial_A G=-G(1/S+1/D)=-3/2$. Thus $m_{210}=-\partial_A G=3/2$.

Three calculations reproduce the remaining self-test values.

- Inserting $r^2$ in the same slice gives $m_{310}=2\int_0^\infty (t^2+2t+2)e^{-2t}\,dt=7/2$.
- At $(3/2,5/2,-1/2)$ the octant rates $(S,D,E)$ are $(4,1,2)$ and $G=1/4$. Integrating $(y+w)^2$ gives $m_{112}=G[2/D^2+2/(DE)+2/E^2]=7/8$.
- For $m_{010}$, put $x=tv,\ y=t(1-v)$ in the octant integral. The Jacobian $t$ cancels $1/r=1/t$. The $w,t$ integrals leave $(2/E)\int_0^1 [vS+(1-v)D]^{-1}\,dv$. This is $1/3$ at $(2,1,1)$, as is $m_{100}$ with the two nuclear rates exchanged. At $(1,1,0)$ and $(1,0,1)$ it gives $2\log 2$ in both orders of $S,D$. The test independently encloses $\log 2=\sum_{n\ge1}2^{-n}/n$ with tail at most $2^{-m}/(m+1)$ after $m$ terms.

From the evidence directory run `python -I -B run.py --self-test` for closed forms alongside the computed enclosures, then `python -I -B run.py` for the full certificate. Its exact rational upper-margin diagnostic uses $b=Z_+$, $d=z(1/b-1)$ and the upper enclosure endpoints $M_{\rm hi},N_{\rm hi}$. It prints the positive number $-(M_{\rm hi}+dN_{\rm hi})/(zN_{\rm hi})$. This is a rigorous lower bound on the magnitude of the true negative normalized form, since $M_p\le M_{\rm hi}<0$ and $0<N_p\le N_{\rm hi}$. A positive margin below $10^{-30}$ rounds to zero in the original outward display. The final JSON line contains the claimed interval.


## Upstream coefficient license


                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.


## Compact logarithmic witnesses and directed integration

This supplement uses the physical-coordinate trial convention of the generating-function proof above. Put \(r=|x_1|,\ s=|x_2|,\ u=|x_1-x_2|,\ R=(r^2+s^2)^{1/2}\) and let \(z\) be the positive rational reference dilation in the input. Here \(A_p=-\tfrac12\Delta-z/r-z/s+z/u+z^2/2\) and \(B=uA_p\). With the common rotation constant omitted, the three full-triangle moments are the inner products of \(\psi,\ B\psi\) in measure \(rs\,dr\,ds\,du\), in the order \(N=\|\psi\|^2,\ M=\langle\psi,B\psi\rangle,\ Q=\|B\psi\|^2\). The endpoint maps include the reference \(z\) as in the preceding proof.

For a support radius \(S>0\) write \(t=R/S\). The correction \(g\) is a rational linear combination, in the following order, of
\[
 H_2 f_{01},\quad H_2 f_{00},\quad H_2 f_{11},\quad
 H_{4a} f_{02},\quad H_{4b} f_{02},\qquad
 f_{dm}(t)=(1-t)_+^3 t^d(\log t)^m .
\]
Here \(H_2=R^2-u^2=2x_1\cdot x_2\),
\(H_{4a}=H_2^2/4-r^2s^2/3\), and \(H_{4b}=(r^2-s^2)^2-R^4/4\).
All three are harmonic homogeneous Cartesian polynomials of their indicated degrees. The last two span two angular test directions at the first possible squared-log order. Their coefficients are fitted and frozen. The radial order-three probe holds the angular factor \(H_2\) fixed. These finite choices do not require an assumed exact expansion of the unknown state.

**Local regularity.** Theorem 1.1 of Fournais et al. gives a Coulomb cusp factor and a universal three-body factor times a locally \(C^{1,1}\) remainder. In their convention \(-\Delta\) the coefficient of \(Z(x_1\cdot x_2)\log R^2\) in the exponent is \((2-\pi)/(12\pi)\). Evaluating their coordinates at \(2x_i\) gives the present \(-\Delta/2\) convention. The physical first term proportional to a logarithm is therefore \(\psi(0) Z(2-\pi)H_2\log R/(3\pi)\), up to a regular degree-two term under a change of scale. The physical linear cusp factor is \(-Z(r+s)+u/2\). The theorem is local in the eigenfunction equation and applies at threshold when the threshold state exists. Its angular prediction informs the trial; the exclusion inequality has no dependence on its coefficient or on the true \(Z_c\). [Fournais et al., Theorem 1.1](https://arxiv.org/pdf/math-ph/0312060#page=3) · [Fock angular recurrence, equations (1)–(4)](https://arxiv.org/abs/2209.09053) · [Threshold state](https://arxiv.org/abs/1908.04883).

**Operator domain.** For any term with harmonic polynomial \(H_K\) and \(D=t\,\partial_t\),
\[
 \Delta(H_K f) = H_K R^{-2} [D^2+(2K+4)D]f .
\]
This includes both derivatives of the cutoff. Near \(R=0\) a derivative of order \(j\le2\) is \(O(R^{K+d-j}(1+|\log R|^m))\), square integrable with six-dimensional measure \(R^5dR\,d\Omega\). Integration by parts after removing a ball gives vanishing inner surface terms. At \(R=S\) the function and its first two derivatives match the exterior zero values. No shell delta measure occurs. Pairwise Coulomb poles multiplied by these bounded functions are locally square integrable transverse to the codimension-three collision sets (or apply the three-dimensional Hardy inequality). The correction belongs to physical \(H^2\). The compact \(u\le\sqrt2 S\) gives finite \(\int u|A_p g|^2\); its weighted norm is finite by Hardy. Thus the physical form proof and weighted realization both apply. All increments vanish outside the hypersphere. The old polynomial-exponential diagonal still integrates the entire exterior without any approximation to the exact tail.

**Finite integral reduction.** Fold by exchange and write \(v=s/r\in[0,1]\), \(w=u/r=1+v(2h-1)\), \(0\le h\le1\), \(G=\sqrt{1+v^2}\), \(r=St/G\). In full-triangle units the measure is \(4S^5t^4v^2 G^{-5}\,dt\,dv\,dh\). Put one factor \(v\) on each vector. For the old trial with polynomial \(p\) and exponential \(e^{-ar-bs-cu}\), use the already verified polynomial \(P=rsu A_p(p e^{-ar-bs-cu}) / e^{-ar-bs-cu}\). The two old fields are \(vp\,e^{-ar-bs-cu}\) and \((P/r^2)e^{-ar-bs-cu}\). For \(H_Kf\), multiply the displayed Laplacian by \(-vu/2\) and add \(v[z-zw(1+1/v)+z^2u/2]H_Kf\). After cancellation the fields have nonnegative powers of the bounded angular variables. The angular endpoints have measure zero.

The elementary radial moments are
\[
 \int_0^1 t^p(\log t)^m dt=(-1)^m m!/(p+1)^{m+1}.
\]
Averaging \(w^k\) over \(h\) gives \(\sum_{j\ {\rm even}}\binom{k}{j}v^j/(j+1)\). The remaining integrals \(I(q,d)=\int_0^1 v^q(1+v^2)^{-d/2}dv\) have rational enclosures. For the starting cases expand \(2^{-d/2}(1-(1-v^2)/2)^{-d/2}\). Before multiplication by \(2^{-d/2}\), the integrated first term is \(1/(q+1)\); successive nonnegative terms have ratio \((d/2+j-1)/(q+2j+1)\) at index \(j\). Beyond the retained terms the maximum of the next ratio and \(1/2\) bounds all later ratios, so a geometric majorant controls the tail. Integer square roots enclose the scale factor. For \(d>2\), let \(b=2^{1-d/2}\). Integration by parts gives
\[
 (d-2)I(0,d)=(d-3)I(0,d-2)+b,\quad (d-2)I(1,d)=1-b,\quad
 (d-2)I(q,d)=(q-1)I(q-2,d-2)-b\quad(q\ge2).
\]
All divisions and endpoint selections in the production integrator round outwards.

**Exponential factor and arithmetic errors.** Set \(W=w/2\). Every monomial \((t/G)^n v^j W^k\) in either old field has magnitude at most one. Expand the decay in Taylor terms on the support. Its nonnegative exponent argument is at most \(C=S(|a|+|b|+2|c|)\); strict positivity of the original perimetric rate sums ensures nonnegative decay throughout the cone. For the scaled initial polynomial of coefficient \(\ell^1\) norm \(L\), the order-\(n\) Lagrange remainder is bounded by \(LC^{n+1}/(n+1)!\). Each shell stops when this falls below \(10^{-31}\). The initial quantization error times \(e^{-x}\le1\) is bounded separately. On the integer grid of spacing \(10^{-75}\), multiplication by the scaled linear rate and division by the next order give a new term error at most \(C e_{n-1}/n + k_n10^{-75}\), where \(k_n\) counts affected coefficients including those rounded to zero. Sum these errors across orders and shells. The multiplier for the field's absolute error in each cross moment is bounded by integrating the absolute radial monomials of the compact field with \(G^{-1},v,W\le1\), retaining the volume factor. The two first-moment orientations must overlap. Pure compact products use only the radial and angular rational enclosures. For each moment add \(2\langle{\rm old},{\rm correction}\rangle+\langle{\rm correction},{\rm correction}\rangle\) with its appropriate pair of fields to the old diagonal. The program verifies the full lower inequality and strictly negative upper form at the claimed rational charges. Integer or exact-fraction arithmetic handles all checking steps. Trial choice by numerical projection occurs offline.

Liverts and Barnea reduce logarithmic-basis matrix elements using Hylleraas coordinates and a common exponential. The radial reduction above retains the separation of log moments, covers unequal and separation-dependent exponentials on the compact support, and bounds the squared strong action and every remainder. [Liverts and Barnea](https://arxiv.org/abs/1401.7507).
