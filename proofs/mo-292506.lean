import OMAStatements.S_mo_292506

namespace GossAux
open OMA.S_mo_292506
open scoped BigOperators
open Finset

universe u

noncomputable def moment {I E K : Type*} [Fintype E] [CommSemiring K]
    (s : Finset I) (f : I → E → K) : K :=
  ∑ x : E, ∏ i ∈ s, f i x

lemma moment_split {I A B E K : Type*} [Fintype A] [Fintype B] [Fintype E] [CommSemiring K]
    [DecidableEq I] (s : Finset I) (e : A × B ≃ E) (f : I → A → K)
    (g : I → B → K) (h : I → E → K) (he : ∀ i x y, h i (e (x, y)) = f i x + g i y) :
    moment s h = ∑ t ∈ s.powerset, moment t f * moment (s \ t) g := by
  unfold moment
  rw [← Fintype.sum_equiv e (fun ab => ∏ i ∈ s, h i (e ab)) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simp_rw [he, Finset.prod_add]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset B)) (t := s.powerset)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := s.powerset)]
  apply Finset.sum_congr rfl
  intro t ht
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

lemma moment_line_zero {I F K E : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    [AddCommGroup E] [Module F E] (s : Finset I) (f : I → E →ₗ[F] K)
    {x : E} (hx : x ≠ 0) [Fintype (F ∙ x : Submodule F E)]
    (hs : s.card < Fintype.card F - 1) :
    moment s (fun i (y : (F ∙ x : Submodule F E)) => f i y) = 0 := by
  classical
  let e := LinearEquiv.toSpanNonzeroSingleton F E x hx
  change (∑ y : (F ∙ x : Submodule F E), ∏ i ∈ s, f i y) = 0
  rw [← Fintype.sum_equiv e.toEquiv (fun c => ∏ i ∈ s, f i (e c).val) _ (fun _ => rfl)]
  simp_rw [e, LinearEquiv.toSpanNonzeroSingleton_apply, map_smul, Algebra.smul_def, Finset.prod_mul_distrib,
    Finset.prod_const, ← map_pow, ← Finset.sum_mul, ← map_sum]
  rw [FiniteField.sum_pow_lt_card_sub_one F s.card hs, map_zero, zero_mul]

/-- Products of total degree below the finite-field threshold sum to zero. -/
lemma moment_zero {I F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    {E : Type u} [AddCommGroup E] [Module F E] [Module.Finite F E] [Fintype E]
    (s : Finset I) (f : I → E →ₗ[F] K)
    (hs : s.card < (Fintype.card F - 1) * Module.finrank F E) :
    moment s (fun i x => f i x) = 0 := by
  classical
  generalize hd : Module.finrank F E = n at hs
  induction n using Nat.strong_induction_on generalizing E s with
  | h n ih =>
    have hn : 0 < n := by
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn] at hs
    have hE : Nontrivial E := (Module.finrank_pos_iff (R := F)).mp (hd ▸ hn)
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    let U : Submodule F E := F ∙ x
    obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U
    let : Fintype U := Fintype.ofFinite U
    let : Fintype V := Fintype.ofFinite V
    have hdU : Module.finrank F U = 1 := finrank_span_singleton hx
    have hdV := Submodule.finrank_add_eq_of_isCompl hUV
    rw [hdU, hd] at hdV
    have hV : Module.finrank F V < n := by omega
    rw [moment_split s (U.prodEquivOfIsCompl V hUV).toEquiv
      (fun i (u : U) => f i u) (fun i (v : V) => f i v)
      (fun i e => f i e) (by intro i u v; exact map_add (f i) u.val v.val)]
    apply Finset.sum_eq_zero
    intro t ht
    by_cases hsmall : t.card < Fintype.card F - 1
    · rw [moment_line_zero t f hx hsmall, zero_mul]
    · have hcard := Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp ht)
      have hrest : (s \ t).card < (Fintype.card F - 1) * Module.finrank F V := by
        rw [← hdV, Nat.mul_add, Nat.mul_one] at hs
        omega
      have hz : moment (s \ t) (fun i (v : V) => f i v) = 0 :=
        ih _ hV (E := V) (s := s \ t) (fun i => (f i).comp V.subtype) rfl hrest
      rw [hz, mul_zero]

lemma valuation_product {I K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))
    (s : Finset I) (f : I → K) (j : ℕ)
    (hf : ∀ i ∈ s, ((j : ℤ) : WithTop ℤ) ≤ v (f i)) :
    (((j * s.card : ℕ) : ℤ) : WithTop ℤ) ≤ v (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [v.map_one]
  | insert x s hx ih =>
    rw [card_insert_of_notMem hx, prod_insert hx, v.map_mul, Nat.mul_succ]
    push_cast
    rw [add_comm]
    exact add_le_add (hf x (mem_insert_self _ _))
      (ih fun i hi => hf i (mem_insert_of_mem hi))

lemma valuation_moment {I F E K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    [AddCommGroup E] [Module F E] [Module.Finite F E] [Fintype E]
    (v : AddValuation K (WithTop ℤ)) (s : Finset I) (f : I → E →ₗ[F] K) (j : ℕ)
    (hf : ∀ x i, i ∈ s → ((j : ℤ) : WithTop ℤ) ≤ v (f i x)) :
    (((((Fintype.card F - 1) * (j * Module.finrank F E)) : ℕ) : ℤ) : WithTop ℤ) ≤
      v (moment s fun i x => f i x) := by
  by_cases hs : s.card < (Fintype.card F - 1) * Module.finrank F E
  · rw [moment_zero s f hs, v.map_zero]
    exact le_top
  · apply v.map_le_sum
    intro x _
    refine le_trans ?_ (valuation_product v s (fun i => f i x) j (hf x))
    norm_cast
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_not_gt hs)

lemma level_antitone {F E K I : Type*} [Field F] [Fintype F]
    [AddCommGroup E] [Module F E] [Field K] [Algebra F K]
    (v : AddValuation K (WithTop ℤ)) (f : I → E →ₗ[F] K) :
    Antitone (level v f) := by
  intro j k hjk x hx i
  apply le_trans _ (hx i)
  exact_mod_cast hjk

/-- A finite segment of the valuation filtration gives a lower bound for the moment. -/
lemma valuation_levels {I T F E K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    [AddCommGroup E] [Module F E] [Module.Finite F E]
    (v : AddValuation K (WithTop ℤ)) (f : T → E →ₗ[F] K) (idx : I → T) (n j : ℕ)
    (s : Finset I) :
    let : Fintype (level v f j) := @Fintype.ofFinite _ (Module.finite_of_finite F)
    (((((Fintype.card F - 1) *
      (j * Module.finrank F (level v f j) +
        ∑ k ∈ Finset.range n, Module.finrank F (level v f (j+1+k)))) : ℕ) : ℤ) : WithTop ℤ) ≤
      v (moment s fun i (x : level v f j) => f (idx i) x) := by
  classical
  induction n generalizing j s with
  | zero =>
    let : Fintype (level v f j) := @Fintype.ofFinite _ (Module.finite_of_finite F)
    simp only [range_zero, sum_empty, add_zero]
    exact valuation_moment v s (fun i => (f (idx i)).comp (level v f j).subtype) j
      (fun x i _ => x.prop (idx i))
  | succ n ih =>
    let W := level v f j
    let : Fintype W := @Fintype.ofFinite W (Module.finite_of_finite F)
    let U := level v f (j+1)
    have hUW : U ≤ W := level_antitone v f (Nat.le_succ _)
    let U' := U.comap W.subtype
    let eU : U' ≃ₗ[F] U := Submodule.comapSubtypeEquivOfLe hUW
    obtain ⟨V, hUV⟩ := Submodule.exists_isCompl U'
    let : Fintype U' := @Fintype.ofFinite U' (Module.finite_of_finite F)
    let : Fintype V := @Fintype.ofFinite V (Module.finite_of_finite F)
    let : Fintype U := @Fintype.ofFinite U (Module.finite_of_finite F)
    change _ ≤ v (moment s fun i (x : W) => f (idx i) x)
    rw [moment_split s (U'.prodEquivOfIsCompl V hUV).toEquiv
      (fun i (u : U') => f (idx i) u.val.val) (fun i (y : V) => f (idx i) y.val.val)
      (fun i (w : W) => f (idx i) w) (by
        intro i x y
        exact map_add (f (idx i)) x.val.val y.val.val)]
    apply v.map_le_sum
    intro t ht
    rw [v.map_mul]
    have stepU := ih (j+1) t
    have eqMoment : moment t (fun i (u : U') => f (idx i) u.val.val) =
        moment t (fun i (u : U) => f (idx i) u.val) := by
      unfold moment
      exact Fintype.sum_equiv eU.toEquiv _ _ (fun _ => rfl)
    rw [eqMoment]
    have stepV := valuation_moment v (s \ t)
      (fun i => ((f (idx i)).comp W.subtype).comp V.subtype) j (fun y i _ => y.val.prop (idx i))
    refine le_trans ?_ (add_le_add stepU stepV)
    have hd := Submodule.finrank_add_eq_of_isCompl hUV
    rw [eU.finrank_eq] at hd
    norm_cast
    rw [Finset.sum_range_succ']
    change (Fintype.card F - 1) * (j * Module.finrank F W +
        ((∑ k ∈ range n, Module.finrank F (level v f (j+1+(k+1)))) + Module.finrank F U)) ≤ _
    have hsum_eq :
        (∑ k ∈ range n, Module.finrank F (level v f (j+1+(k+1)))) =
          ∑ k ∈ range n, Module.finrank F (level v f ((j+1)+1+k)) :=
      Finset.sum_congr rfl fun k _ =>
        congrArg (fun m => Module.finrank F (level v f m)) (by omega)
    rw [hsum_eq, ← hd]
    exact le_of_eq (by ring)

end GossAux

open OMA.S_mo_292506 GossAux Finset in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_292506.main := by
  classical
  intro F J K _ _ _ _ _ _ W _ t L v _ hp i
  let : Fintype W := @Fintype.ofFinite W (Module.finite_of_finite F)
  let f : Fin t → W →ₗ[F] K := fun h => (L h).comp W.subtype
  let I := Σ h : Fin t, Fin (i h)
  have htop : level v f 1 = ⊤ := by
    apply eq_top_iff.mpr
    intro x _ h
    have hpos := hp x h
    change (1 : WithTop ℤ) ≤ v (L h x)
    rcases eq_or_ne (v (L h x)) ⊤ with hval | hval
    · simp [hval]
    · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hval
      rw [← hm] at hpos ⊢
      norm_cast at hpos ⊢
  let : Fintype (level v f 1) := @Fintype.ofFinite _ (Module.finite_of_finite F)
  let e : (level v f 1) ≃ₗ[F] W :=
    (LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv
  have hsum : moment (Finset.univ : Finset I) (fun z (w : level v f 1) => f z.1 w) =
      ∑ w : W, ∏ h : Fin t, L h w ^ i h := by
    unfold moment
    apply Fintype.sum_equiv e.toEquiv
    intro w
    change (∏ z : Σ h : Fin t, Fin (i h), L z.1 (w.val : W)) = ∏ h : Fin t, L h (w.val : W) ^ i h
    simp [Fintype.prod_sigma, Finset.prod_const]
  change weightedDimension v f ≤ _
  unfold weightedDimension
  apply ciSup_le
  intro n
  cases n with
  | zero =>
    have hh := valuation_levels v f (fun z : I => z.1) 0 1 (Finset.univ : Finset I)
    dsimp only at hh
    rw [hsum] at hh
    refine le_trans ?_ hh
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    exact_mod_cast Nat.zero_le _
  | succ n =>
    have hh := valuation_levels v f (fun z : I => z.1) n 1 (Finset.univ : Finset I)
    dsimp only at hh
    rw [hsum] at hh
    rw [Finset.sum_range_succ']
    have hsum_eq :
        (∑ k ∈ range n, Module.finrank F (level v f (k+1+1))) =
          ∑ k ∈ range n, Module.finrank F (level v f (1+1+k)) :=
      Finset.sum_congr rfl fun k _ =>
        congrArg (fun m => Module.finrank F (level v f m)) (by omega)
    rw [hsum_eq]
    simpa only [Nat.one_mul, Nat.zero_add, add_comm] using hh
