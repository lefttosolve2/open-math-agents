import OMAStatements.S_mo_401492

/-!
The three colours are the complex cube roots of unity. Near the threshold,
each vertex variable lies within a tenth of one of these roots. The edge
terms force the two endpoints more than one half apart, so rounding gives a
proper colouring. Conversely, complete an edge of a proper colouring to an
equilateral triangle, then shrink all coordinates along a common radius.
The intermediate value theorem gives an exact zero inside the open disks.
Related use of cube roots of unity for graph colouring appears in Section 3
of C. Lee and J. Watrous, Detecting mixed-unitary quantum channels is NP-hard.
https://cs.uwaterloo.ca/~watrous/Papers/MixedUnitaryHard.pdf
-/

noncomputable section
open OMA.S_mo_401492
namespace OMA.S_mo_401492

section
open Complex

def energy (a b c : ℂ) : ℝ := normSq (a-b) + normSq (b-c) + normSq (c-a)

def edgeTerm (a b c u v w : ℂ) : ℂ :=
  (a-b)*(u-v) + (b-c)*(v-w) + (c-a)*(w-u)

theorem energy_eq (a b c : ℂ) :
    energy a b c = 3 * (normSq a + normSq b + normSq c) - normSq (a+b+c) := by
  simp only [energy, normSq_apply, add_re, add_im, sub_re, sub_im]
  ring

theorem disk_sq {a : ℂ} (ha : ‖a‖ ≤ 1) : normSq a ≤ 1 := by
  rw [← Complex.sq_norm]
  nlinarith [norm_nonneg a]

theorem energy_le {a b c : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    energy a b c ≤ 9 := by
  rw [energy_eq]
  linarith [disk_sq ha,disk_sq hb,disk_sq hc,normSq_nonneg (a+b+c)]

theorem cross_le (a b : ℂ) : 2 * (a*b).re ≤ normSq a + normSq b := by
  simp only [Complex.mul_re, normSq_apply]
  nlinarith [sq_nonneg (a.re-b.re), sq_nonneg (a.im+b.im)]

theorem edge_energy (a b c u v w : ℂ) :
    2 * (edgeTerm a b c u v w).re ≤ energy a b c + energy u v w := by
  simp only [edgeTerm,energy,Complex.add_re]
  linarith [cross_le (a-b) (u-v),cross_le (b-c) (v-w),cross_le (c-a) (w-u)]

theorem edge_le {a b c u v w : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    (edgeTerm a b c u v w).re ≤ 9 := by
  linarith [edge_energy a b c u v w,energy_le ha hb hc,energy_le hu hv hw]

theorem sub_disk_sq {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : normSq (a-b) ≤ 4 := by
  rw [← Complex.sq_norm]
  nlinarith [norm_sub_le a b,norm_nonneg (a-b)]

theorem edge_separates {a b c u v w : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : 8.9 ≤ (edgeTerm a b c u v w).re) : 0.5 < ‖a-b‖ := by
  have he := edge_energy a b c u v w
  rw [energy] at he
  nlinarith [energy_le hu hv hw,sub_disk_sq hb hc,sub_disk_sq hc ha,Complex.sq_norm (a-b),
    norm_nonneg (a-b)]

end

section
open Complex
open scoped ComplexConjugate

def eps : ℝ := 1 / 1000000000000

def vertexTerm (a b c u : ℂ) : ℂ := a*u + b*u + c*u + a*b*c

theorem disk_mul {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
  rw [norm_mul]; exact (mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem vertex_le {a b c u : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hu : ‖u‖ ≤ 1) : (vertexTerm a b c u).re ≤ 4 := by
  simp only [vertexTerm,Complex.add_re]
  linarith [(re_le_norm _).trans (disk_mul ha hu), (re_le_norm _).trans (disk_mul hb hu),
    (re_le_norm _).trans (disk_mul hc hu), (re_le_norm _).trans (disk_mul (disk_mul ha hb) hc)]

theorem near_conj {a u : ℂ} (ha : ‖a‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (h : 1-eps ≤ (a*u).re) : ‖a - conj u‖ ≤ 0.00001 := by
  have id : ‖a-conj u‖^2 = normSq a + normSq u - 2*(a*u).re := by
    rw [Complex.sq_norm]; simp only [normSq_apply, sub_re, sub_im, conj_re, conj_im, mul_re]; ring
  unfold eps at h
  nlinarith [disk_sq ha, disk_sq hu, norm_nonneg (a-conj u)]

theorem near_cube {a b c u : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (hu : ‖u‖ ≤ 1) (h : 4-eps ≤ (vertexTerm a b c u).re) : ‖a^3-1‖ < 0.001 := by
  simp only [vertexTerm,Complex.add_re] at h
  have h1 := (re_le_norm _).trans (disk_mul ha hu)
  have h2 := (re_le_norm _).trans (disk_mul hb hu)
  have h3 := (re_le_norm _).trans (disk_mul hc hu)
  have h4 := (re_le_norm _).trans (disk_mul (disk_mul ha hb) hc)
  have xa := near_conj ha hu (by linarith)
  have xb := near_conj hb hu (by linarith)
  have xc := near_conj hc hu (by linarith)
  have xp : ‖a*b*c-1‖ ≤ 0.00001 := by
    simpa using near_conj (a:=a*b*c) (u:=1) (disk_mul (disk_mul ha hb) hc)
      (by simp) (by simp only [mul_one]; linarith)
  have ab : ‖a-b‖ ≤ 0.00002 := by
    have v := norm_sub_le_norm_sub_add_norm_sub a (conj u) b
    rw [norm_sub_rev (conj u) b] at v; linarith
  have ac : ‖a-c‖ ≤ 0.00002 := by
    have v := norm_sub_le_norm_sub_add_norm_sub a (conj u) c
    rw [norm_sub_rev (conj u) c] at v; linarith
  have hA : ‖(a*a)*(a-c)‖ ≤ 0.00002 := by
    rw [norm_mul]; exact (mul_le_mul (disk_mul ha ha) ac (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hB : ‖(a*c)*(a-b)‖ ≤ 0.00002 := by
    rw [norm_mul]; exact (mul_le_mul (disk_mul ha hc) ab (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [show a^3-1=(a*a)*(a-c)+(a*c)*(a-b)+(a*b*c-1) by ring]
  exact lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hA hB)) xp)) (by norm_num)

end

section
open Complex
open scoped ComplexConjugate

def omega : ℂ := ⟨-1/2, Real.sqrt 3 / 2⟩

theorem omega_eq : omega^2 + omega + 1 = 0 := by
  apply Complex.ext <;> norm_num [omega,pow_two,Complex.mul_re,Complex.mul_im] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem omega_cube : omega^3 = 1 := by
  linear_combination (omega-1) * omega_eq

theorem omega_norm : ‖omega‖ = 1 := by
  have h : normSq omega = 1 := by
    simp only [normSq_apply,omega]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  nlinarith [Complex.sq_norm omega,norm_nonneg omega]

def palette (i : Fin 3) : ℂ := if i=0 then 1 else if i=1 then omega else omega^2

theorem palette_norm (i : Fin 3) : ‖palette i‖ = 1 := by
  fin_cases i <;> norm_num [palette,norm_pow,omega_norm]

theorem palette_cube (i : Fin 3) : (palette i)^3 = 1 := by
  have h : (omega^2)^3 = 1 := by rw [show (omega^2)^3 = (omega^3)^2 by ring,omega_cube]; norm_num
  fin_cases i <;> norm_num [palette,omega_cube,h]

theorem third_color {i j : Fin 3} (h : i ≠ j) : ∃ k : Fin 3, palette i + palette j + palette k = 0 := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim |
    first | (refine ⟨0,?_⟩; norm_num [palette, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide, show (1:Fin 3) ≠ 0 by decide]; linear_combination omega_eq) |
            (refine ⟨1,?_⟩; norm_num [palette, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide, show (1:Fin 3) ≠ 0 by decide]; linear_combination omega_eq) |
            (refine ⟨2,?_⟩; norm_num [palette, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide, show (1:Fin 3) ≠ 0 by decide]; linear_combination omega_eq)

theorem close_color {a : ℂ} (ha : ‖a^3-1‖ < 0.001) : ∃ i : Fin 3, ‖a-palette i‖ < 0.1 := by
  have pair : (a-omega)*(a-omega^2) = a^2+a+1 := by
    linear_combination -a * omega_eq + omega_cube
  have fact : (a-1)*(a-omega)*(a-omega^2) = a^3-1 := by
    rw [mul_assoc,pair]; ring
  rw [← fact,norm_mul,norm_mul] at ha
  by_contra! hn
  have h0 : 0.1 ≤ ‖a-1‖ := by simpa [palette] using hn 0
  have h1 : 0.1 ≤ ‖a-omega‖ := by simpa [palette] using hn 1
  have h2 : 0.1 ≤ ‖a-omega^2‖ := by simpa [palette] using hn 2
  have h3 : (0.1:ℝ)*0.1*0.1 ≤ ‖a-1‖ * ‖a-omega‖ * ‖a-omega^2‖ := by gcongr
  linarith

theorem edge_self (a b c : ℂ) : edgeTerm a b c (conj a) (conj b) (conj c) = (energy a b c : ℂ) := by
  simp only [edgeTerm,← map_sub,Complex.mul_conj,energy,Complex.ofReal_add]

theorem edge_perfect {i j k : Fin 3} (h : palette i + palette j + palette k = 0) :
    edgeTerm (palette i) (palette j) (palette k) (conj (palette i)) (conj (palette j))
      (conj (palette k)) = 9 := by
  rw [edge_self,energy_eq,h]
  norm_num [← Complex.sq_norm,palette_norm]

end

section
open Complex
open scoped ComplexConjugate

def vertexValue {n m : ℕ} (z : Coord n m → ℂ) (i : Fin n) : ℂ :=
  vertexTerm (z (.inl (i,0))) (z (.inl (i,1))) (z (.inl (i,2))) (z (.inl (i,3)))

def edgeValue {n m : ℕ} (l r : Fin m → Fin n) (z : Coord n m → ℂ) (i : Fin m) : ℂ :=
  edgeTerm (z (.inl (l i,0))) (z (.inl (r i,0))) (z (.inr (i,0)))
    (z (.inr (i,1))) (z (.inr (i,2))) (z (.inr (i,3)))

def score {n m : ℕ} (l r : Fin m → Fin n) (z : Coord n m → ℂ) : ℂ :=
  (∑ i,vertexValue z i) + ∑ i,edgeValue l r z i

theorem cutoff_real (n m : ℕ) : (cutoff n m : ℝ) = 4*n+9*m-eps := by
  simp [cutoff,eps]

theorem deficits {n m : ℕ} {l r : Fin m → Fin n} {z : Coord n m → ℂ}
    (hd : ∀ t, ‖z t‖ ≤ 1) (hs : score l r z = (cutoff n m : ℂ)) :
    (∀ i, 4-eps ≤ (vertexValue z i).re) ∧ (∀ i, 9-eps ≤ (edgeValue l r z i).re) := by
  have hv (i) : 0 ≤ 4-(vertexValue z i).re := sub_nonneg.mpr (vertex_le (hd _) (hd _) (hd _) (hd _))
  have he (i) : 0 ≤ 9-(edgeValue l r z i).re :=
    sub_nonneg.mpr (edge_le (hd _) (hd _) (hd _) (hd _) (hd _) (hd _))
  have h := congrArg Complex.re hs
  simp only [score,add_re,re_sum,ratCast_re] at h
  rw [cutoff_real] at h
  have htot : (∑ i, (4-(vertexValue z i).re)) + (∑ i, (9-(edgeValue l r z i).re)) = eps := by
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  constructor
  · intro i
    have k := Finset.single_le_sum (s:=Finset.univ) (fun j _ => hv j) (Finset.mem_univ i)
    linarith [Finset.sum_nonneg (s:=Finset.univ) (fun j _ => he j)]
  · intro i
    have k := Finset.single_le_sum (s:=Finset.univ) (fun j _ => he j) (Finset.mem_univ i)
    linarith [Finset.sum_nonneg (s:=Finset.univ) (fun j _ => hv j)]

theorem sound {n m : ℕ} {l r : Fin m → Fin n} {z : Coord n m → ℂ}
    (hd : ∀ t, ‖z t‖ ≤ 1) (hs : score l r z = (cutoff n m : ℂ)) :
    ∃ col : Fin n → Fin 3, ∀ i, col (l i) ≠ col (r i) := by
  obtain ⟨hv,he⟩ := deficits hd hs
  have round (i : Fin n) : ∃ j : Fin 3, ‖z (.inl (i,0)) - palette j‖ < 0.1 :=
    close_color (near_cube (hd _) (hd _) (hd _) (hd _) (hv i))
  choose col hc using round
  refine ⟨col,fun i hi => ?_⟩
  have h := he i
  have sep : 0.5 < ‖z (.inl (l i,0)) - z (.inl (r i,0))‖ := by
    apply edge_separates (c:=z (.inr (i,0))) (u:=z (.inr (i,1))) (v:=z (.inr (i,2)))
      (w:=z (.inr (i,3))) (hd _) (hd _) (hd _) (hd _) (hd _) (hd _)
    exact le_trans (by norm_num [eps] : (8.9:ℝ) ≤ 9-eps) h
  have k := norm_sub_le_norm_sub_add_norm_sub (z (.inl (l i,0))) (palette (col (l i))) (z (.inl (r i,0)))
  rw [norm_sub_rev (palette _) (z _),hi] at k
  have hl := hc (l i)
  rw [hi] at hl
  linarith [hc (r i)]

end

section
open Complex
open scoped ComplexConjugate

theorem vertex_scaled (t : ℂ) (i : Fin 3) :
    vertexTerm (t*palette i) (t*palette i) (t*palette i) (t*conj (palette i)) = 3*t^2+t^3 := by
  let a := palette i
  change vertexTerm (t*a) (t*a) (t*a) (t*conj a) = _
  rw [show vertexTerm (t*a) (t*a) (t*a) (t*conj a) = 3*t^2*(a*conj a)+t^3*a^3 by unfold vertexTerm; ring]
  rw [Complex.mul_conj',palette_cube i,palette_norm i]
  norm_num

theorem edge_scaled (t a b c u v w : ℂ) :
    edgeTerm (t*a) (t*b) (t*c) (t*u) (t*v) (t*w) = t^2*edgeTerm a b c u v w := by
  unfold edgeTerm; ring

def assignment {n m : ℕ} (l r : Fin m → Fin n) (col : Fin n → Fin 3) (k : Fin m → Fin 3) :
    Coord n m → ℂ
  | .inl (i,j) => ![palette (col i),palette (col i),palette (col i),conj (palette (col i))] j
  | .inr (i,j) => ![palette (k i),conj (palette (col (l i))),conj (palette (col (r i))),conj (palette (k i))] j

theorem assignment_norm {n m : ℕ} (l r : Fin m → Fin n) (col : Fin n → Fin 3)
    (k : Fin m → Fin 3) (v : Coord n m) : ‖assignment l r col k v‖ = 1 := by
  rcases v with ⟨i,j⟩ | ⟨i,j⟩ <;> fin_cases j <;> simp [assignment,palette_norm]

theorem assignment_score {n m : ℕ} (l r : Fin m → Fin n) (col : Fin n → Fin 3)
    (k : Fin m → Fin 3) (hk : ∀ i, palette (col (l i)) + palette (col (r i)) + palette (k i) = 0)
    (t : ℂ) : score l r (fun v => t * assignment l r col k v) =
      n*(3*t^2+t^3) + m*(9*t^2) := by
  have hv (i : Fin n) : vertexValue (fun v => t * assignment l r col k v) i = 3*t^2+t^3 := by
    exact vertex_scaled t (col i)
  have he (i : Fin m) : edgeValue l r (fun v => t * assignment l r col k v) i = 9*t^2 := by
    simp only [edgeValue,assignment]
    rw [edge_scaled]
    exact (congrArg (t^2 * ·) (edge_perfect (hk i))).trans (mul_comm _ _)
  simp [score,hv,he] <;> ring

theorem interior {n m : ℕ} (hn : 0 < n) (l r : Fin m → Fin n)
    (col : Fin n → Fin 3) (hc : ∀ i, col (l i) ≠ col (r i)) :
    ∃ z : Coord n m → ℂ, (∀ v, ‖z v‖ < 1) ∧ score l r z = (cutoff n m : ℂ) := by
  choose k hk using fun i => third_color (hc i)
  let f (t : ℝ) := (n:ℝ)*(3*t^2+t^3)+m*(9*t^2)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg m
  have hlo : f 0 < (cutoff n m : ℝ) := by rw [cutoff_real]; simp [f,eps]; linarith
  have hhi : (cutoff n m : ℝ) < f 1 := by rw [cutoff_real]; simp [f,eps]; linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hf.continuousOn
    (show (cutoff n m : ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨hlo.le,hhi.le⟩)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (by intro h; subst t; linarith)
  refine ⟨fun v => (t:ℂ) * assignment l r col k v,fun v => ?_,?_⟩
  · rw [norm_mul,assignment_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht1
  · rw [assignment_score l r col k hk]
    dsimp [f] at he
    exact_mod_cast he

end

section
open MvPolynomial

def valRow {ν : Type*} (z : ν → ℂ) (a : ℚ × Finset ν) : ℂ :=
  (a.1 : ℂ) * ∏ v ∈ a.2, z v

theorem eval_rows {n m : ℕ} (l r : Fin m → Fin n) (z : Coord n m → ℂ) :
    eval z (polynomial l r) = ∑ i : Row n m, valRow z (entries l r i) := by
  simp [polynomial,valRow]

theorem multilinear {n m : ℕ} (l r : Fin m → Fin n) (v : Coord n m) :
    degreeOf v (polynomial l r) ≤ 1 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun i _ => ?_)
  refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
  simp only [degreeOf_X]
  rw [Finset.sum_ite_eq]
  split <;> decide

theorem block_value {ν : Type*} [DecidableEq ν] (z : ν → ℂ) {a b u v : ν}
    (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) :
    (∑ j : Fin 4, valRow z (block a b u v j)) = (z a-z b)*(z u-z v) := by
  simp [Fin.sum_univ_four,block,valRow,hau,hav,hbu,hbv]; ring

theorem vertex_value {n m : ℕ} (z : Coord n m → ℂ) (i : Fin n) :
    (∑ j : Fin 4, valRow z (vertexRows i j)) = vertexValue z i := by
  simp [Fin.sum_univ_four,vertexRows,valRow,vertexValue,vertexTerm,Finset.prod_insert,
    show (0:Fin 4) ≠ 3 by decide,show (1:Fin 4) ≠ 3 by decide,show (2:Fin 4) ≠ 3 by decide,
    show (0:Fin 4) ≠ 1 by decide,show (0:Fin 4) ≠ 2 by decide,show (1:Fin 4) ≠ 2 by decide] <;> ring

theorem edges_value {n m : ℕ} (l r : Fin m → Fin n) (z : Coord n m → ℂ) (i : Fin m) :
    (∑ k : Fin 3, ∑ j : Fin 4, valRow z (edgeRows l r i k j)) = edgeValue l r z i := by
  rw [Fin.sum_univ_three]
  simp only [edgeRows,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  rw [block_value,block_value,block_value]
  all_goals first | rfl | (simp <;> decide)

theorem eval_score {n m : ℕ} (l r : Fin m → Fin n) (z : Coord n m → ℂ) :
    eval z (polynomial l r) = score l r z - (cutoff n m : ℂ) := by
  rw [eval_rows]
  simp only [Row,Fintype.sum_sum_type,Fintype.sum_prod_type,entries]
  simp [score,valRow,← vertex_value,← edges_value]
  <;> ring

end

section
open MvPolynomial

theorem short_row {n m : ℕ} (l r : Fin m → Fin n) (i : Row n m) : ((entries l r i).2).card ≤ 3 := by
  rcases i with _ | ⟨v,j⟩ | ⟨e,k,j⟩
  · simp [entries]
  · fin_cases j <;> first | exact Finset.card_le_three | exact Finset.card_le_two.trans (by decide)
  · fin_cases k <;> fin_cases j <;> exact Finset.card_le_two.trans (by decide)

theorem small_coeff {n m : ℕ} (l r : Fin m → Fin n) (i : Row n m) :
    (entries l r i).1 = -cutoff n m ∨ (entries l r i).1 = 1 ∨ (entries l r i).1 = -1 := by
  rcases i with _ | ⟨v,j⟩ | ⟨e,k,j⟩
  · exact Or.inl rfl
  · fin_cases j <;> exact Or.inr (Or.inl rfl)
  · fin_cases k <;> fin_cases j <;> first | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

theorem cubic {n m : ℕ} (l r : Fin m → Fin n) : (polynomial l r).totalDegree ≤ 3 := by
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa [totalDegree_X] using short_row l r i

theorem row_count (n m : ℕ) : Fintype.card (Row n m) = 1+4*n+12*m := by
  simp [Row]; omega

theorem var_count (n m : ℕ) : Fintype.card (Coord n m) = 4*n+4*m := by
  simp [Coord]; omega

end

section
open MvPolynomial Complex

def atPoint {ν : Type*} (x : (ν ⊕ ν) → ℝ) (i : ν) : ℂ := ⟨x (.inl i),x (.inr i)⟩

theorem parts_correct {ν : Type*} (x : (ν ⊕ ν) → ℝ) (l : List ν) :
    ((l.map (atPoint x)).prod).re = atReal x (parts l).1 ∧
    ((l.map (atPoint x)).prod).im = atReal x (parts l).2 := by
  induction l with
  | nil => simp [parts]
  | cons i l ih =>
    simp only [List.map_cons,List.prod_cons,Complex.mul_re,Complex.mul_im,ih.1,ih.2,atPoint]
    simp only [parts,map_sub,map_add,map_mul]
    simp [atReal,add_comm]

theorem split_input {ν κ : Type*} [Fintype κ] (a b : κ → ℚ) (l : κ → List ν)
    (x : (ν ⊕ ν) → ℝ) : eval (atPoint x) (inputPoly a b l) =
      ⟨atReal x (rePoly a b l),atReal x (imPoly a b l)⟩ := by
  have hc (j) : eval (atPoint x) (((l j).map X).prod) = ((l j).map (atPoint x)).prod := by
    rw [map_list_prod]; simp [List.map_map,Function.comp_def]
  apply Complex.ext
  · simp only [inputPoly,map_sum,map_mul,eval_C,hc,re_sum,Complex.mul_re,rePoly,map_sub]
    simp [atReal,(parts_correct x _).1,(parts_correct x _).2,add_comm]
  · simp only [inputPoly,map_sum,map_mul,eval_C,hc,im_sum,Complex.mul_im,imPoly,map_add]
    simp [atReal,(parts_correct x _).1,(parts_correct x _).2,add_comm]

theorem disk_test {ν κ : Type*} [Fintype κ] (a b : κ → ℚ) (l : κ → List ν)
    (c : ℂ) (s : ℝ) (hs : 0 ≤ s) (closed : Bool) :
    (∃ z : ν → ℂ, (∀ i, within closed ‖z i-c‖ s) ∧ eval z (inputPoly a b l) = 0) ↔
    ∃ x : (ν ⊕ ν) → ℝ, (∀ i, within closed
      ((x (.inl i)-c.re)^2+(x (.inr i)-c.im)^2) (s^2)) ∧
      atReal x (rePoly a b l) = 0 ∧ atReal x (imPoly a b l) = 0 := by
  have hd (z : ℂ) : within closed ‖z-c‖ s ↔
      within closed ((z.re-c.re)^2+(z.im-c.im)^2) (s^2) := by
    have hq : ‖z-c‖^2 = (z.re-c.re)^2+(z.im-c.im)^2 := by
      rw [Complex.sq_norm]; simp [normSq_apply,pow_two]
    rw [← hq]
    cases closed <;> simp only [within,Bool.false_eq_true,if_false,if_true] <;>
      constructor <;> intro h <;> nlinarith [norm_nonneg (z-c)]
  constructor
  · rintro ⟨z,hz,hp⟩
    let x := Sum.elim (fun i => (z i).re) (fun i => (z i).im)
    have hx : atPoint x = z := by funext i; rfl
    have eq := split_input a b l x
    rw [hx,hp] at eq
    exact ⟨x,fun i => (hd _).mp (hz i),(congrArg Complex.re eq).symm,(congrArg Complex.im eq).symm⟩
  · rintro ⟨x,hdx,hr,hi⟩
    refine ⟨atPoint x,fun i => (hd _).mpr (hdx i),?_⟩
    rw [split_input,hr,hi]; rfl

end

end OMA.S_mo_401492

open OMA.S_mo_401492 MvPolynomial Complex

theorem OMA.solution : type_of% @OMA.S_mo_401492.main := by
  constructor
  · intro n m l r hn
    refine ⟨var_count n m,row_count n m,fun i => ⟨short_row l r i,small_coeff l r i⟩,
      cubic l r,multilinear l r,fun closed => ⟨?_,?_⟩⟩
    · rintro ⟨z,hz,h⟩
      apply sound (z:=z)
      · intro i; cases closed
        · exact (hz i : ‖z i‖ < 1).le
        · exact hz i
      · exact sub_eq_zero.mp ((eval_score l r z).symm.trans h)
    · rintro ⟨color,hc⟩
      obtain ⟨z,hz,h⟩ := interior hn l r color hc
      refine ⟨z,fun i => ?_,?_⟩
      · cases closed
        · exact hz i
        · exact (hz i).le
      · rw [eval_score,h,sub_self]
  · intro n t a b l c s hs closed
    exact disk_test a b l c s hs closed
