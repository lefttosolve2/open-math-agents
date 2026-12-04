import OMAStatements.S_mo_449184
import Mathlib

namespace OMA.MO449184

open OMA.S_mo_449184 Module

variable {K : Type} [Field K]

def coord (S : Finset (Fin 4)) : Submodule K (Fin 4 → K) :=
  Submodule.span K ((fun k : Fin 4 => (Pi.single k 1 : Fin 4 → K)) '' (S : Set (Fin 4)))

def lt4 (i : Fin 4) : Finset (Fin 4) := Finset.univ.filter (fun k : Fin 4 => k < i)

def UT (A : Matrix (Fin 4) (Fin 4) K) : Prop := ∀ i j : Fin 4, j < i → A i j = 0

lemma mem_coord (S : Finset (Fin 4)) (v : Fin 4 → K) :
    v ∈ (coord S : Submodule K (Fin 4 → K)) ↔ ∀ k, k ∉ S → v k = 0 := by
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      intro r hr
      have : r ≠ k := fun h => hr (h ▸ hk)
      simp [this]
    | zero => intro r _; simp
    | add x y _ _ hx hy => intro r hr; simp [hx r hr, hy r hr]
    | smul a x _ hx => intro r hr; simp [hx r hr]
  · intro hv
    rw [pi_eq_sum_univ v]
    refine Submodule.sum_mem _ (fun k _ => ?_)
    by_cases hk : k ∈ S
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, ?_⟩)
      ext j
      simp [Pi.single_apply, eq_comm]
    · simp [hv k hk]

lemma finrank_coord (S : Finset (Fin 4)) :
    finrank K (coord S : Submodule K (Fin 4 → K)) = S.card := by
  have hli := (Pi.basisFun K (Fin 4)).linearIndependent.comp (fun k : S => (k : Fin 4))
    Subtype.val_injective
  have h := finrank_span_eq_card hli
  rw [Fintype.card_coe] at h
  have hset : Set.range ((Pi.basisFun K (Fin 4)) ∘ fun k : S => (k : Fin 4)) =
      (fun k : Fin 4 => (Pi.single k 1 : Fin 4 → K)) '' (S : Set (Fin 4)) := by
    ext v
    simp [Pi.basisFun_apply]
  rw [← h, coord, ← hset]

lemma coord_inf (S T : Finset (Fin 4)) :
    (coord S ⊓ coord T : Submodule K (Fin 4 → K)) = coord (S ∩ T) := by
  ext v
  simp only [Submodule.mem_inf, mem_coord, Finset.mem_inter, not_and_or]
  constructor
  · rintro ⟨h1, h2⟩ k hk
    rcases hk with hk | hk
    exacts [h1 k hk, h2 k hk]
  · intro h
    exact ⟨fun k hk => h k (Or.inl hk), fun k hk => h k (Or.inr hk)⟩

lemma Vplus_eq (i : Fin 4) : (Vplus i : Submodule K (Fin 4 → K)) = coord (lt4 i) := by
  simp [Vplus, coord, lt4]

lemma inj_of_det (A : Matrix (Fin 4) (Fin 4) K) (h : A.det ≠ 0) :
    Function.Injective (Matrix.toLin' A) := by
  intro x y hxy
  by_contra hne
  apply h
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨x - y, sub_ne_zero.mpr hne, ?_⟩
  simp only [Matrix.toLin'_apply] at hxy
  rw [Matrix.mulVec_sub, hxy, sub_self]

lemma map_coord (A : Matrix (Fin 4) (Fin 4) K) (hA : Function.Injective (Matrix.toLin' A))
    (S T : Finset (Fin 4)) (hST : ∀ r k, A r k ≠ 0 → k ∈ S → r ∈ T) (hcard : S.card = T.card) :
    (coord S).map (Matrix.toLin' A) = coord T := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro x ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, mem_coord] at hy
    rw [mem_coord]
    intro r hr
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero (fun k _ => ?_)
    by_cases hk : k ∈ S
    · have : A r k = 0 := by
        by_contra h
        exact hr (hST r k h hk)
      simp [this]
    · simp [hy k hk]
  · rw [finrank_coord T, ← hcard, ← finrank_coord (K := K) S]
    exact (Submodule.equivMapOfInjective _ hA _).finrank_eq.symm

lemma map_UT (A : Matrix (Fin 4) (Fin 4) K) (hA : Function.Injective (Matrix.toLin' A))
    (hU : UT A) (j : Fin 4) : (coord (lt4 j)).map (Matrix.toLin' A) = coord (lt4 j) := by
  refine map_coord A hA _ _ (fun r k h hk => ?_) rfl
  simp only [lt4, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  by_contra hr
  exact h (hU r k (lt_of_lt_of_le hk (not_lt.mp hr)))

lemma core (b m u : Matrix (Fin 4) (Fin 4) K) (hb : Function.Injective (Matrix.toLin' b))
    (hbU : UT b) (hm : Function.Injective (Matrix.toLin' m))
    (hu : Function.Injective (Matrix.toLin' u)) (huU : UT u) (f : Fin 4 → Fin 4)
    (hf : Function.Injective f) (hmf : ∀ r k, m r k ≠ 0 → r = f k) (i j : Fin 4) :
    finrank K ↥(Vplus i ⊓ Vflag (b * m * u) j) = (lt4 i ∩ (lt4 j).image f).card := by
  have h1 : Vflag (b * m * u) j = (coord ((lt4 j).image f)).map (Matrix.toLin' b) := by
    rw [Vflag, Vplus_eq, Matrix.toLin'_mul, Matrix.toLin'_mul, Submodule.map_comp,
      Submodule.map_comp, map_UT u hu huU,
      map_coord m hm (lt4 j) ((lt4 j).image f)
        (fun r k h hk => by rw [hmf r k h]; exact Finset.mem_image_of_mem f hk)
        (Finset.card_image_of_injective _ hf).symm]
  have h2 : (coord (lt4 i) ⊓ (coord ((lt4 j).image f)).map (Matrix.toLin' b) :
      Submodule K (Fin 4 → K)) =
      (coord (lt4 i) ⊓ coord ((lt4 j).image f)).map (Matrix.toLin' b) := by
    rw [Submodule.map_inf _ hb, map_UT b hb hbU i]
  rw [h1, Vplus_eq, h2, ← (Submodule.equivMapOfInjective _ hb _).finrank_eq, coord_inf,
    finrank_coord]

end OMA.MO449184

namespace OMA.MO449184

open OMA.S_mo_449184 Module

variable {K : Type} [Field K]

lemma symp_entry (A : Matrix (Fin 4) (Fin 4) K) (a b : Fin 4) :
    (A.transpose * J * A : Matrix (Fin 4) (Fin 4) K) a b =
      A 0 a * A 3 b + A 1 a * A 2 b - A 2 a * A 1 b - A 3 a * A 0 b := by
  simp [Matrix.mul_apply, Fin.sum_univ_four, J]
  ring

lemma symp_col (A : Matrix (Fin 4) (Fin 4) K) (a p : Fin 4) (h : ∀ r, r ≠ p → A r a = 0)
    (b : Fin 4) :
    (A.transpose * J * A : Matrix (Fin 4) (Fin 4) K) a b = A p a * J p (Fin.rev p) * A (Fin.rev p) b := by
  rw [symp_entry]
  fin_cases p <;> simp_all [J] <;> ring

lemma symp_col2 (A : Matrix (Fin 4) (Fin 4) K) (a p q : Fin 4) (hqp : q ≠ p)
    (h : ∀ r, r ≠ p → r ≠ q → A r a = 0) (b : Fin 4) :
    (A.transpose * J * A : Matrix (Fin 4) (Fin 4) K) a b = A p a * J p (Fin.rev p) * A (Fin.rev p) b +
      A q a * J q (Fin.rev q) * A (Fin.rev q) b := by
  rw [symp_entry]
  fin_cases p <;> fin_cases q <;> simp_all [J] <;> ring

lemma J_rev_ne (k : Fin 4) : (J : Matrix (Fin 4) (Fin 4) K) k (Fin.rev k) ≠ 0 := by
  fin_cases k <;> simp [J]


lemma J_mul_J : (J : Matrix (Fin 4) (Fin 4) K) * J = -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [J, Matrix.mul_apply, Fin.sum_univ_four]

lemma det_J_ne : (J : Matrix (Fin 4) (Fin 4) K).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (J_mul_J (K := K))
  simp [Matrix.det_mul, h, Matrix.det_neg] at this
  norm_num at this

lemma det_ne_of_symp (A : Matrix (Fin 4) (Fin 4) K) (h : IsSymp A) : A.det ≠ 0 := by
  intro h0
  have := congrArg Matrix.det h
  simp [Matrix.det_mul, Matrix.det_transpose, h0] at this
  exact det_J_ne this.symm

lemma symp_mul {a b : Matrix (Fin 4) (Fin 4) K} (ha : IsSymp a) (hb : IsSymp b) :
    IsSymp (a * b) := by
  unfold IsSymp at *
  rw [Matrix.transpose_mul]
  calc b.transpose * a.transpose * J * (a * b) = b.transpose * (a.transpose * J * a) * b := by
        simp only [Matrix.mul_assoc]
    _ = J := by rw [ha, hb]

lemma UT_mul {a b : Matrix (Fin 4) (Fin 4) K} (ha : UT a) (hb : UT b) : UT (a * b) := by
  intro i j hij
  simp only [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  by_cases hk : k < i
  · simp [ha i k hk]
  · simp [hb k j (lt_of_lt_of_le hij (not_lt.mp hk))]

lemma InBplus_mul {a b : Matrix (Fin 4) (Fin 4) K} (ha : InBplus a) (hb : InBplus b) :
    InBplus (a * b) :=
  ⟨symp_mul ha.1 hb.1, UT_mul ha.2 hb.2⟩

lemma InBplus_one : InBplus (1 : Matrix (Fin 4) (Fin 4) K) := by
  refine ⟨by simp [IsSymp], fun i j h => ?_⟩
  exact Matrix.one_apply_ne (ne_of_gt h)

def binv (c : Matrix (Fin 4) (Fin 4) K) : Matrix (Fin 4) (Fin 4) K := -(J * c.transpose * J)


lemma binv_mul (c : Matrix (Fin 4) (Fin 4) K) (hc : IsSymp c) : binv c * c = 1 := by
  unfold IsSymp at hc
  unfold binv
  calc -(J * c.transpose * J) * c = -(J * (c.transpose * J * c)) := by
        simp only [Matrix.neg_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hc, J_mul_J, neg_neg]

lemma mul_binv (c : Matrix (Fin 4) (Fin 4) K) (hc : IsSymp c) : c * binv c = 1 :=
  mul_eq_one_comm.mp (binv_mul c hc)

lemma binv_symp (c : Matrix (Fin 4) (Fin 4) K) (hc : IsSymp c) : IsSymp (binv c) := by
  have h1 := mul_binv c hc
  unfold IsSymp at *
  calc (binv c).transpose * J * binv c
      = (binv c).transpose * (c.transpose * J * c) * binv c := by rw [hc]
    _ = (c * binv c).transpose * J * (c * binv c) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = J := by rw [h1]; simp

lemma binv_UT (c : Matrix (Fin 4) (Fin 4) K) (hc : UT c) : UT (binv c) := by
  intro i j hij
  have h10 := hc 1 0 (by decide)
  have h20 := hc 2 0 (by decide)
  have h30 := hc 3 0 (by decide)
  have h21 := hc 2 1 (by decide)
  have h31 := hc 3 1 (by decide)
  have h32 := hc 3 2 (by decide)
  simp only [binv, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_four, Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> simp [J] at hij ⊢ <;> simp [h10, h20, h30, h21, h31, h32]

lemma binv_mem (c : Matrix (Fin 4) (Fin 4) K) (hc : InBplus c) : InBplus (binv c) :=
  ⟨binv_symp c hc.1, binv_UT c hc.2⟩

def xa1 (t : K) : Matrix (Fin 4) (Fin 4) K := !![1, t, 0, 0; 0, 1, 0, 0; 0, 0, 1, -t; 0, 0, 0, 1]
def xa2 (t : K) : Matrix (Fin 4) (Fin 4) K := !![1, 0, 0, 0; 0, 1, t, 0; 0, 0, 1, 0; 0, 0, 0, 1]
def xa12 (t : K) : Matrix (Fin 4) (Fin 4) K := !![1, 0, t, 0; 0, 1, 0, t; 0, 0, 1, 0; 0, 0, 0, 1]
def xlong (t : K) : Matrix (Fin 4) (Fin 4) K := !![1, 0, 0, t; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

lemma xa1_mem (t : K) : InBplus (xa1 t) := by
  refine ⟨?_, ?_⟩
  · unfold IsSymp
    ext a b
    rw [symp_entry]
    fin_cases a <;> fin_cases b <;> simp [xa1, J]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [xa1] at h ⊢

lemma xa2_mem (t : K) : InBplus (xa2 t) := by
  refine ⟨?_, ?_⟩
  · unfold IsSymp
    ext a b
    rw [symp_entry]
    fin_cases a <;> fin_cases b <;> simp [xa2, J]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [xa2] at h ⊢

lemma xa12_mem (t : K) : InBplus (xa12 t) := by
  refine ⟨?_, ?_⟩
  · unfold IsSymp
    ext a b
    rw [symp_entry]
    fin_cases a <;> fin_cases b <;> simp [xa12, J]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [xa12] at h ⊢

lemma xlong_mem (t : K) : InBplus (xlong t) := by
  refine ⟨?_, ?_⟩
  · unfold IsSymp
    ext a b
    rw [symp_entry]
    fin_cases a <;> fin_cases b <;> simp [xlong, J]
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [xlong] at h ⊢

end OMA.MO449184

namespace OMA.MO449184

open OMA.S_mo_449184 Module

variable {K : Type} [Field K]

lemma step1 (h : Matrix (Fin 4) (Fin 4) K) :
    ∃ c : Matrix (Fin 4) (Fin 4) K, InBplus c ∧ ∃ p : Fin 4, ∀ r, r ≠ p → (c * h) r 0 = 0 := by
  by_cases h3 : h 3 0 = 0
  · by_cases h2 : h 2 0 = 0
    · by_cases h1 : h 1 0 = 0
      · refine ⟨1, InBplus_one, 0, ?_⟩
        intro r hr
        fin_cases r <;> simp_all
      · refine ⟨xa1 (-(h 0 0 / h 1 0)), xa1_mem _, 1, ?_⟩
        intro r hr
        fin_cases r <;> simp [Matrix.mul_apply, Fin.sum_univ_four, xa1, h2, h3] at hr ⊢
        field_simp
        ring
    · refine ⟨xa12 (-(h 0 0 / h 2 0)) * xa2 (-(h 1 0 / h 2 0)),
        InBplus_mul (xa12_mem _) (xa2_mem _), 2, ?_⟩
      intro r hr
      fin_cases r <;> simp [Matrix.mul_apply, Fin.sum_univ_four, xa12, xa2, h3] at hr ⊢ <;>
        field_simp <;> ring
  · refine ⟨xlong (-((h 0 0 + h 2 0 / h 3 0 * h 1 0) / h 3 0)) * xa12 (-(h 1 0 / h 3 0)) *
      xa1 (h 2 0 / h 3 0),
      InBplus_mul (InBplus_mul (xlong_mem _) (xa12_mem _)) (xa1_mem _), 3, ?_⟩
    intro r hr
    fin_cases r <;> simp [Matrix.mul_apply, Fin.sum_univ_four, xlong, xa12, xa1] at hr ⊢ <;>
      field_simp <;> ring

def Shape (g : Matrix (Fin 4) (Fin 4) K) (p q : Fin 4) : Prop :=
  q ≠ p ∧ q ≠ Fin.rev p ∧ (∀ r, r ≠ p → g r 0 = 0) ∧ (∀ r, r ≠ p → r ≠ q → g r 1 = 0)

lemma col0_facts (g : Matrix (Fin 4) (Fin 4) K) (hg : IsSymp g) (p : Fin 4)
    (h0 : ∀ r, r ≠ p → g r 0 = 0) :
    g p 0 ≠ 0 ∧ g (Fin.rev p) 3 ≠ 0 ∧ g (Fin.rev p) 1 = 0 ∧ g (Fin.rev p) 2 = 0 := by
  have e : ∀ b, g p 0 * J p (Fin.rev p) * g (Fin.rev p) b = J 0 b := by
    intro b
    rw [← symp_col g 0 p h0 b]
    exact congrFun (congrFun hg 0) b
  have e3 := e 3
  have e1 := e 1
  have e2 := e 2
  have hJ := J_rev_ne (K := K) p
  generalize (J : Matrix (Fin 4) (Fin 4) K) p (Fin.rev p) = jj at e3 e1 e2 hJ
  simp [J] at e3 e1 e2
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [h] at e3
  · intro h; simp [h] at e3
  · rcases e1 with (h | h) | h
    · exact absurd h (by intro h'; simp [h'] at e3)
    · exact absurd h hJ
    · exact h
  · rcases e2 with (h | h) | h
    · exact absurd h (by intro h'; simp [h'] at e3)
    · exact absurd h hJ
    · exact h

lemma step2 (g : Matrix (Fin 4) (Fin 4) K) (hg : IsSymp g) (p : Fin 4)
    (h0 : ∀ r, r ≠ p → g r 0 = 0) : ∃ c : Matrix (Fin 4) (Fin 4) K, InBplus c ∧ ∃ q, Shape (c * g) p q := by
  obtain ⟨_, _, hr1, _⟩ := col0_facts g hg p h0
  fin_cases p
  · simp at hr1 h0
    by_cases hu : g 2 1 = 0
    · refine ⟨1, InBplus_one, 1, by decide, by decide, ?_, ?_⟩ <;> intro r <;>
        fin_cases r <;> simp_all
    · refine ⟨xa2 (-(g 1 1 / g 2 1)), xa2_mem _, 2, by decide, by decide, ?_, ?_⟩ <;> intro r <;>
        fin_cases r <;> simp_all [Matrix.mul_apply, Fin.sum_univ_four, xa2]
  · simp at hr1 h0
    by_cases hu : g 3 1 = 0
    · refine ⟨1, InBplus_one, 0, by decide, by decide, ?_, ?_⟩ <;> intro r <;>
        fin_cases r <;> simp_all
    · refine ⟨xlong (-(g 0 1 / g 3 1)), xlong_mem _, 3, by decide, by decide, ?_, ?_⟩ <;>
        intro r <;> fin_cases r <;> simp_all [Matrix.mul_apply, Fin.sum_univ_four, xlong]
  · simp at hr1 h0
    by_cases hu : g 3 1 = 0
    · refine ⟨1, InBplus_one, 0, by decide, by decide, ?_, ?_⟩ <;> intro r <;>
        fin_cases r <;> simp_all
    · refine ⟨xlong (-(g 0 1 / g 3 1)), xlong_mem _, 3, by decide, by decide, ?_, ?_⟩ <;>
        intro r <;> fin_cases r <;> simp_all [Matrix.mul_apply, Fin.sum_univ_four, xlong]
  · simp at hr1 h0
    by_cases hu : g 2 1 = 0
    · refine ⟨1, InBplus_one, 1, by decide, by decide, ?_, ?_⟩ <;> intro r <;>
        fin_cases r <;> simp_all
    · refine ⟨xa2 (-(g 1 1 / g 2 1)), xa2_mem _, 2, by decide, by decide, ?_, ?_⟩ <;> intro r <;>
        fin_cases r <;> simp_all [Matrix.mul_apply, Fin.sum_univ_four, xa2]

lemma bruhat (h : Matrix (Fin 4) (Fin 4) K) (hh : IsSymp h) :
    ∃ c : Matrix (Fin 4) (Fin 4) K, InBplus c ∧ ∃ p q, Shape (c * h) p q := by
  obtain ⟨c1, hc1, p, hp⟩ := step1 h
  obtain ⟨c2, hc2, q, hq⟩ := step2 (c1 * h) (symp_mul hc1.1 hh) p hp
  exact ⟨c2 * c1, InBplus_mul hc2 hc1, p, q, by rwa [Matrix.mul_assoc]⟩

end OMA.MO449184

namespace OMA.MO449184

open OMA.S_mo_449184 Module

variable {K : Type} [Field K]

lemma rev_ne (p : Fin 4) : Fin.rev p ≠ p := by
  fin_cases p <;> decide

lemma shape_facts (g : Matrix (Fin 4) (Fin 4) K) (hg : IsSymp g) (p q : Fin 4)
    (hs : Shape g p q) :
    g p 0 ≠ 0 ∧ g q 1 ≠ 0 ∧ g (Fin.rev q) 2 ≠ 0 ∧ g (Fin.rev p) 3 ≠ 0 ∧
      g (Fin.rev p) 2 = 0 := by
  obtain ⟨hqp, _, h0, h1⟩ := hs
  obtain ⟨hp0, hr3, _, hr2⟩ := col0_facts g hg p h0
  have e : g p 1 * J p (Fin.rev p) * g (Fin.rev p) 2 +
      g q 1 * J q (Fin.rev q) * g (Fin.rev q) 2 = J 1 2 := by
    rw [← symp_col2 g 1 p q hqp h1 2]
    exact congrFun (congrFun hg 1) 2
  have hJ1 : (J : Matrix (Fin 4) (Fin 4) K) 1 2 = 1 := by simp [J]
  rw [hr2, hJ1] at e
  refine ⟨hp0, ?_, ?_, hr3, hr2⟩
  · intro h
    simp [h] at e
  · intro h
    simp [h] at e

lemma flip_of_lift (σ : Equiv.Perm (Fin 4)) (w : Matrix (Fin 4) (Fin 4) K)
    (hw : IsWeylLift σ w) (k : Fin 4) : σ (Fin.rev k) = Fin.rev (σ k) := by
  have hcol : ∀ r, r ≠ σ k → w r k = 0 := by
    intro r hr
    by_contra h
    exact hr ((hw.2 r k).mp h)
  have e := symp_col w k (σ k) hcol (Fin.rev k)
  rw [show (w.transpose * J * w : Matrix (Fin 4) (Fin 4) K) = J from hw.1] at e
  have hne : w (Fin.rev (σ k)) (Fin.rev k) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at e
    exact J_rev_ne k e
  exact ((hw.2 _ _).mp hne).symm

lemma lt4_one : lt4 1 = {0} := by decide

lemma lt4_two : lt4 2 = {0, 1} := by decide

lemma comb1 : ∀ a b : Fin 4, (∀ i : Fin 4, (lt4 i ∩ {a}).card = (lt4 i ∩ {b}).card) → a = b := by
  decide

lemma comb2 : ∀ a a' b' : Fin 4, a ≠ a' → a ≠ b' →
    (∀ i : Fin 4, (lt4 i ∩ {a, a'}).card = (lt4 i ∩ {a, b'}).card) → a' = b' := by
  decide

theorem mainProof (σ : Equiv.Perm (Fin 4)) (w h : Matrix (Fin 4) (Fin 4) K)
    (hw : IsWeylLift σ w) (hh : IsSymp h) : RelPos w h ↔ FlagPos σ h := by
  constructor
  · rintro ⟨b1, b2, hb1, hb2, rfl⟩ i j
    exact core b1 w b2 (inj_of_det _ (det_ne_of_symp _ hb1.1)) hb1.2
      (inj_of_det _ (det_ne_of_symp _ hw.1)) (inj_of_det _ (det_ne_of_symp _ hb2.1)) hb2.2
      σ σ.injective (fun r k hr => (hw.2 r k).mp hr) i j
  · intro hF
    obtain ⟨c, hc, p, q, hs⟩ := bruhat h hh
    set g := c * h with hgdef
    have hg : IsSymp g := symp_mul hc.1 hh
    obtain ⟨hp0, hq1, hrq2, hrp3, hrp2⟩ := shape_facts g hg p q hs
    obtain ⟨hqp, hqr, h0, h1⟩ := hs
    have hpr : Fin.rev p ≠ p := rev_ne p
    have hqrq : Fin.rev q ≠ q := rev_ne q
    have hrqp : Fin.rev q ≠ p := fun e => hqr (by rw [← e, Fin.rev_rev])
    have hrqrp : Fin.rev q ≠ Fin.rev p := fun e => hqp (Fin.rev_injective e)
    have hrpq : Fin.rev p ≠ q := fun e => hqr e.symm
    let f : Fin 4 → Fin 4 := ![p, q, Fin.rev q, Fin.rev p]
    have hf : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [f] at hab ⊢
      all_goals first
        | exact absurd hab hqp | exact absurd hab.symm hqp
        | exact absurd hab hpr | exact absurd hab.symm hpr
        | exact absurd hab hqrq | exact absurd hab.symm hqrq
        | exact absurd hab hrqp | exact absurd hab.symm hrqp
        | exact absurd hab hrqrp | exact absurd hab.symm hrqrp
        | exact absurd hab hrpq | exact absurd hab.symm hrpq
    have hdiag : ∀ k, g (f k) k ≠ 0 := by
      intro k
      fin_cases k
      exacts [hp0, hq1, hrq2, hrp3]
    have hzero : ∀ k j : Fin 4, j < k → g (f k) j = 0 := by
      intro k j hjk
      fin_cases k <;> fin_cases j <;> simp [f] at hjk ⊢
      · exact h0 q hqp
      · exact h0 _ hrqp
      · exact h1 _ hrqp hqrq
      · exact h0 _ hpr
      · exact h1 _ hpr hrpq
      · exact hrp2
    let m : Matrix (Fin 4) (Fin 4) K := Matrix.of fun r k => if r = f k then g r k else 0
    let u : Matrix (Fin 4) (Fin 4) K := Matrix.of fun k j => g (f k) j / g (f k) k
    have hfs : Function.Surjective f := Finite.surjective_of_injective hf
    have hmu : m * u = g := by
      ext r j
      obtain ⟨k0, rfl⟩ := hfs r
      rw [Matrix.mul_apply, Finset.sum_eq_single k0]
      · have hd := hdiag k0
        simp only [m, u, Matrix.of_apply, ↓reduceIte]
        field_simp
      · intro k _ hk
        have hne : f k0 ≠ f k := fun e => hk (hf e).symm
        simp [m, hne]
      · intro h0
        exact absurd (Finset.mem_univ _) h0
    have huU : UT u := by
      intro k j hjk
      simp [u, hzero k j hjk]
    have hdetu : u.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular (fun i j h => huU i j h)]
      simp [u, hdiag]
    have hdetg : g.det ≠ 0 := det_ne_of_symp g hg
    have hdetm : m.det ≠ 0 := by
      intro h0
      apply hdetg
      rw [← hmu, Matrix.det_mul, h0, zero_mul]
    have hmf : ∀ r k, m r k ≠ 0 → r = f k := by
      intro r k hr
      by_contra hne
      exact hr (by simp [m, hne])
    have hb := binv_mem c hc
    have hbc := binv_mul c hc.1
    have hbmu : binv c * m * u = h := by
      rw [Matrix.mul_assoc, hmu, hgdef, ← Matrix.mul_assoc, hbc, Matrix.one_mul]
    have hcore := core (binv c) m u (inj_of_det _ (det_ne_of_symp _ hb.1)) hb.2
      (inj_of_det _ hdetm) (inj_of_det _ (by rw [hdetu]; exact one_ne_zero)) huU f hf hmf
    have key : ∀ i j : Fin 4,
        (lt4 i ∩ (lt4 j).image σ).card = (lt4 i ∩ (lt4 j).image f).card := by
      intro i j
      have := hcore i j
      rw [hbmu, hF i j] at this
      exact this
    have hσ0 : σ 0 = p := by
      apply comb1
      intro i
      have := key i 1
      rw [lt4_one, Finset.image_singleton, Finset.image_singleton] at this
      exact this
    have hσ1 : σ 1 = q := by
      have hne : p ≠ σ 1 := by
        rw [← hσ0]
        exact fun e => absurd (σ.injective e) (by decide)
      refine comb2 p (σ 1) q hne (fun e => hqp e.symm) (fun i => ?_)
      have := key i 2
      rw [lt4_two, Finset.image_insert, Finset.image_singleton, Finset.image_insert,
        Finset.image_singleton, hσ0] at this
      exact this
    have hflip := flip_of_lift σ w hw
    have hσf : ∀ k, σ k = f k := by
      intro k
      fin_cases k
      · exact hσ0
      · exact hσ1
      · have := hflip 1
        rw [hσ1] at this
        exact this
      · have := hflip 0
        rw [hσ0] at this
        exact this
    let b2 : Matrix (Fin 4) (Fin 4) K := Matrix.of fun k j => g (σ k) j / w (σ k) k
    have hwd : ∀ k, w (σ k) k ≠ 0 := fun k => (hw.2 (σ k) k).mpr rfl
    have hwb2 : w * b2 = g := by
      ext r j
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm r)]
      · simp only [b2, Matrix.of_apply, Equiv.apply_symm_apply]
        have hw' : w r (σ.symm r) ≠ 0 := by simpa using hwd (σ.symm r)
        rw [mul_div_assoc', mul_div_cancel_left₀ _ hw']
      · intro k _ hk
        have hz : w r k = 0 := by
          by_contra h0
          exact hk (by rw [(hw.2 r k).mp h0, Equiv.symm_apply_apply])
        simp [hz]
      · intro h0
        exact absurd (Finset.mem_univ _) h0
    have hb2U : UT b2 := by
      intro k j hjk
      simp [b2, hσf k, hzero k j hjk]
    have hb2S : IsSymp b2 := by
      unfold IsSymp
      calc b2.transpose * J * b2 = b2.transpose * (w.transpose * J * w) * b2 := by
            rw [show (w.transpose * J * w : Matrix (Fin 4) (Fin 4) K) = J from hw.1]
        _ = (w * b2).transpose * J * (w * b2) := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = J := by rw [hwb2]; exact hg
    refine ⟨binv c, b2, hb, ⟨hb2S, hb2U⟩, ?_⟩
    rw [Matrix.mul_assoc, hwb2, hgdef, ← Matrix.mul_assoc, hbc, Matrix.one_mul]

end OMA.MO449184

theorem OMA.solution : type_of% @OMA.S_mo_449184.main := by
  intro K _ σ w h hw hh
  exact OMA.MO449184.mainProof σ w h hw hh
