import OMAStatements.S_arxiv_2405_16179

/-!
An extra-incoming-edge counterexample to the exact formal root.

Canonical statement: @max-otc, PR#110710.
Background: Elisenda Feliu and Nidhi Kaihnsa, Network reduction and absence
of Hopf bifurcations in dual phosphorylation networks with three intermediates,
Studies in Applied Mathematics157(3)(2026),e70268 (refereed),
https://doi.org/10.1111/sapm.70268 ; https://arxiv.org/abs/2405.16179
The standard two-species oscillator pattern is due to Ilya Prigogine and
Rene Lefever, Symmetry Breaking Instabilities in Dissipative Systems. II,
J.Chem.Phys.48(4)(1968),1695-1700 (refereed), DOI10.1063/1.1668896.

All required algebra and code are newly derived here; no external Hopf
result or other target proof is assumed. The essential new argument uses
an extra edge0->I, allowed by the formal complex-content guard, to make
removing I->X destroy all positive equilibria. This does not refute an
isolated-three-edge motif formulation or the source's restricted theorem.
-/

namespace OwnCRN
open OMA.S_arxiv_2405_16179 Polynomial
noncomputable section

def O : Cpx 4 := ![0,0,0,0]
def A : Cpx 4 := ![1,0,0,0]
def I : Cpx 4 := intermediate 1
def Y : Cpx 4 := ![0,0,1,0]
def Z : Cpx 4 := ![0,0,0,1]
def U : Cpx 4 := ![0,0,2,1]
def V : Cpx 4 := ![0,0,3,0]
def g : List (Edge 4) := [(A,I),(I,A),(I,O),(O,I),(O,Y),(Y,O),(Y,Z),(U,V)]

def rate {K : Type*} [CommRing K] (e : Edge 4) : K :=
  if e.1 2 = 2 then 2 else if e.2 3 = 1 then 2 else 1

def flux : Edge 4 → ℝ := rate

def h : Fin 4 → ℝ := ![1,1,1,1/2]
def dh : Fin 4 → ℝ := ![0,0,0,1]

lemma nodup : g.Nodup := by decide
lemma no_loops : ∀ e ∈ g, e.1 ≠ e.2 := by decide
lemma content : ∀ e ∈ g, (e.1 1 = 0 ∨ e.1 = intermediate 1) ∧
    (e.2 1 = 0 ∨ e.2 = intermediate 1) := by decide
lemma positive_flux (e : Edge 4) : 0 < flux e := by
  unfold flux rate
  split_ifs <;> norm_num
lemma positive_h (i : Fin 4) : 0 < h i := by
  fin_cases i <;> norm_num [h]
lemma balanced (i : Fin 4) : balance g flux i = 0 := by
  fin_cases i <;> norm_num [balance,g,flux,rate,O,A,I,Y,Z,U,V,intermediate,Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Fin.lt_def]
lemma zero_balanced (i : Fin 4) : balance g (fun _ => (0 : ℝ)) i = 0 := by
  simp [balance]

lemma erased_list : g.erase (I,A) = [(A,I),(I,O),(O,I),(O,Y),(Y,O),(Y,Z),(U,V)] := by decide

lemma erased_balance (v : Edge 4 → ℝ) :
    balance (g.erase (I,A)) v 0 = - v (A,I) := by
  rw [erased_list]
  norm_num [balance,O,A,I,Y,Z,U,V,intermediate,Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Fin.lt_def]

lemma erased_no_hopf : ¬ simpleHopf (g.erase (I,A)) := by
  rintro ⟨v,dv,h,dh,ω,velocity,q,hv,hh,hbal,rest⟩
  have hp := hv (A,I) (by decide)
  have he := hbal 0
  rw [erased_balance] at he
  linarith

end
end OwnCRN

namespace OwnCRN
open OMA.S_arxiv_2405_16179 Polynomial
noncomputable section

lemma det_formula {K : Type*} [CommRing K] (b : K) (z : K) :
    Matrix.det (!![z+1,-1,0,0; -1,z+2,0,0;
      0,0,z-1,-2*b; 0,0,2,z+2*b] : Matrix (Fin 4) (Fin 4) K) =
        (z^2+3*z+1) * (z^2+(2*b-1)*z+2*b) := by
  let B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) K :=
    Matrix.fromBlocks !![z+1,-1; -1,z+2] 0 0 !![z-1,-2*b; 2,z+2*b]
  have hm : (!![z+1,-1,0,0; -1,z+2,0,0;
      0,0,z-1,-2*b; 0,0,2,z+2*b] : Matrix (Fin 4) (Fin 4) K) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv B := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hm, Matrix.det_reindex_self]
  change Matrix.det (Matrix.fromBlocks _ _ _ _) = _
  rw [Matrix.det_fromBlocks_zero₂₁]
  norm_num [Matrix.det_fin_two]
  ring

lemma char_generic {K : Type*} [CommRing K] (b z : K) :
    charValue g (rate (K:=K)) ![1,1,1,b] z =
      (z^2+3*z+1) * (z^2+(2*b-1)*z+2*b) := by
  unfold charValue
  have hm : (fun i j : Fin 4 => (if i=j then z else 0) -
      (g.map fun e => ((e.2 i : K) - e.1 i) * rate e * (e.1 j : K)).sum *
        (![1,1,1,b] : Fin 4 → K) j) =
      !![z+1,-1,0,0; -1,z+2,0,0; 0,0,z-1,-2*b; 0,0,2,z+2*b] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [g,rate,O,A,I,Y,Z,U,V,intermediate,Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff,Fin.lt_def] <;> ring
  rw [hm]
  exact det_formula b z

lemma char_at (z : ℂ) :
    charValue g (fun e => (flux e : ℂ)) (fun i => (h i : ℂ)) z =
      (z^2+1) * (z^2+3*z+1) := by
  have hv : (fun e => (flux e : ℂ)) = rate := by
    funext e
    unfold flux rate
    split_ifs <;> norm_num [Polynomial.C_ofNat]
  have hh : (fun i => (h i : ℂ)) = ![1,1,1,1/2] := by
    ext i
    fin_cases i <;> norm_num [h]
  rw [hv,hh,char_generic]
  ring

lemma char_path (z : ℂ[X]) :
    charValue g (fun e => C (flux e : ℂ) + X * C ((0 : ℝ) : ℂ))
      (fun i => C (h i : ℂ) + X * C (dh i : ℂ)) z =
      (z^2+3*z+1) * (z^2+2*X*z+1+2*X) := by
  have hv : (fun e => C (flux e : ℂ) + X * C ((0 : ℝ) : ℂ)) = rate := by
    funext e
    unfold flux rate
    split_ifs <;> norm_num [Polynomial.C_ofNat]
  have hh : (fun i => C (h i : ℂ) + X * C (dh i : ℂ)) =
      ![1,1,1,C (1/2 : ℂ)+X] := by
    ext i
    fin_cases i <;> norm_num [h,dh]
  rw [hv,hh,char_generic]
  have hc : (2 : ℂ[X]) * C (1/2 : ℂ) = 1 := by
    rw [show (2 : ℂ[X]) = C (2 : ℂ) by simp [Polynomial.C_ofNat], ← Polynomial.C_mul]
    norm_num
  have h1 : 2*(C (1/2 : ℂ)+X)-1 = (2 : ℂ[X])*X := by linear_combination hc
  have h2 : 2*(C (1/2 : ℂ)+X) = (1 : ℂ[X])+2*X := by linear_combination hc
  rw [h1,h2]
  ring

end
end OwnCRN

namespace OwnCRN
open OMA.S_arxiv_2405_16179 Polynomial
noncomputable section

def q : ℂ[X] := X^2+3*X+1

lemma q_imaginary (b : ℝ) (hb : q.eval ((b : ℂ)*Complex.I) = 0) : b = 0 := by
  have he := congrArg Complex.im hb
  norm_num [q,Complex.mul_im,pow_two] at he
  linarith

lemma path_coefficient :
    (charValue g (fun e => C (flux e : ℂ) + X * C ((0 : ℝ) : ℂ))
      (fun i => C (h i : ℂ) + X * C (dh i : ℂ))
      (C Complex.I + X * C (-1+Complex.I))).coeff 1 = 0 := by
  rw [char_path]
  have c0 : Complex.I^2+1 = 0 := by simp
  have c1 : 2*Complex.I*(-1+Complex.I)+2*Complex.I+2 = 0 := by
    ring_nf
    simp
  have c2 : (-1+Complex.I)^2+2*(-1+Complex.I) = (-2 : ℂ) := by
    ring_nf
    norm_num
  have hb : (C Complex.I + X*C (-1+Complex.I))^2 +
      2*X*(C Complex.I + X*C (-1+Complex.I))+1+2*X = (-2 : ℂ[X])*X^2 := by
    calc
      _ = C (Complex.I^2+1) +
          X*C (2*Complex.I*(-1+Complex.I)+2*Complex.I+2) +
          X^2*C ((-1+Complex.I)^2+2*(-1+Complex.I)) := by
        simp only [map_add,map_mul,map_pow,map_one,Polynomial.C_ofNat]
        ring
      _ = (-2 : ℂ[X])*X^2 := by rw [c0,c1,c2]; norm_num [Polynomial.C_ofNat]; ring
  rw [hb]
  rw [show ((C Complex.I + X*C (-1+Complex.I))^2+
      3*(C Complex.I + X*C (-1+Complex.I))+1) * ((-2 : ℂ[X])*X^2) =
      (((C Complex.I + X*C (-1+Complex.I))^2+
      3*(C Complex.I + X*C (-1+Complex.I))+1)*(-2))*X^2 by ring]
  rw [Polynomial.coeff_mul_X_pow']
  norm_num

lemma full_hopf : simpleHopf g := by
  refine ⟨flux,fun _ => 0,h,dh,1,-1+Complex.I,q,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e he
    exact positive_flux e
  · exact positive_h
  · exact balanced
  · exact zero_balanced
  · norm_num
  · norm_num
  · intro z
    simpa [q] using char_at z
  · exact q_imaginary
  · left
    norm_num [q]
  · simpa only [Complex.ofReal_one,one_mul] using path_coefficient

end
end OwnCRN

open OwnCRN OMA.S_arxiv_2405_16179
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2405_16179.main) := by
  intro H
  have he := H 4 g 1 A O nodup no_loops (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) content
  exact erased_no_hopf (he.mp full_hopf)
