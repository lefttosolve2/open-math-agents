import OMAStatements.S_mo_419963

namespace MO419963Proof

open OMA.S_mo_419963 TrivSqZeroExt

private lemma eq_inl_add_inr {k : Type*} [Field k] (x : A k) :
    x = inl (fst x) + inr (snd x) := by
  ext <;> simp

private lemma mul_inr_eq {k : Type*} [Field k] (x : A k) (m : k × k) :
    x * inr m = inr (fst x • m) := by
  conv_lhs => rw [eq_inl_add_inr x]
  rw [add_mul, inr_mul_inr, add_zero, inl_mul_inr]

private lemma mem_U_iff (k : Type*) [Field k] (x : A k) :
    x ∈ U k ↔ ∃ c : k, x = inr (c, 0) := by
  constructor
  · intro hx
    rw [U, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨r, rfl⟩
    refine ⟨fst r, ?_⟩
    rw [mul_comm, u, mul_inr_eq]
    simp
  · rintro ⟨c, rfl⟩
    rw [U, Ideal.mem_span_singleton]
    refine ⟨inl c, ?_⟩
    rw [mul_comm, u, inl_mul_inr]
    simp

private lemma mem_V_iff (k : Type*) [Field k] (x : A k) :
    x ∈ V k ↔ ∃ c : k, x = inr (0, c) := by
  constructor
  · intro hx
    rw [V, Ideal.mem_span_singleton] at hx
    rcases hx with ⟨r, rfl⟩
    refine ⟨fst r, ?_⟩
    rw [mul_comm, v, mul_inr_eq]
    simp
  · rintro ⟨c, rfl⟩
    rw [V, Ideal.mem_span_singleton]
    refine ⟨inl c, ?_⟩
    rw [mul_comm, v, inl_mul_inr]
    simp

private lemma u_ne_zero (k : Type*) [Field k] : u k ≠ 0 := by
  intro h
  have h1 : ((1 : k), (0 : k)) = (0, 0) := by
    simpa [u] using congrArg snd h
  exact one_ne_zero (congrArg Prod.fst h1)

private lemma v_ne_zero (k : Type*) [Field k] : v k ≠ 0 := by
  intro h
  have h1 : ((0 : k), (1 : k)) = (0, 0) := by
    simpa [v] using congrArg snd h
  exact one_ne_zero (congrArg Prod.snd h1)

private lemma isAtom_U (k : Type*) [Field k] : IsAtom (U k) := by
  refine ⟨?_, ?_⟩
  · intro hbot
    have hu : u k ∈ (⊥ : Ideal (A k)) := hbot ▸ Ideal.subset_span (Set.mem_singleton (u k))
    rw [Ideal.mem_bot] at hu
    exact u_ne_zero k hu
  · intro I hI
    rw [eq_bot_iff]
    intro x hxI
    rw [Ideal.mem_bot]
    rcases (mem_U_iff k x).mp (hI.le hxI) with ⟨c, rfl⟩
    by_contra hne
    have hc : c ≠ 0 := by
      intro hc0
      apply hne
      ext <;> simp [hc0]
    have huI : u k ∈ I := by
      have hmul : inl c⁻¹ * inr (c, (0 : k)) ∈ I := I.mul_mem_left (inl c⁻¹) hxI
      have heq : inl c⁻¹ * inr (c, (0 : k)) = u k := by
        rw [inl_mul_inr, u]
        simp [inv_mul_cancel₀ hc]
      rwa [heq] at hmul
    have hle : U k ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr huI)
    exact not_le_of_gt hI hle

private lemma isAtom_V (k : Type*) [Field k] : IsAtom (V k) := by
  refine ⟨?_, ?_⟩
  · intro hbot
    have hv : v k ∈ (⊥ : Ideal (A k)) := hbot ▸ Ideal.subset_span (Set.mem_singleton (v k))
    rw [Ideal.mem_bot] at hv
    exact v_ne_zero k hv
  · intro I hI
    rw [eq_bot_iff]
    intro x hxI
    rw [Ideal.mem_bot]
    rcases (mem_V_iff k x).mp (hI.le hxI) with ⟨c, rfl⟩
    by_contra hne
    have hc : c ≠ 0 := by
      intro hc0
      apply hne
      ext <;> simp [hc0]
    have hvI : v k ∈ I := by
      have hmul : inl c⁻¹ * inr ((0 : k), c) ∈ I := I.mul_mem_left (inl c⁻¹) hxI
      have heq : inl c⁻¹ * inr ((0 : k), c) = v k := by
        rw [inl_mul_inr, v]
        simp [inv_mul_cancel₀ hc]
      rwa [heq] at hmul
    have hle : V k ≤ I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hvI)
    exact not_le_of_gt hI hle

private lemma disjoint_UV (k : Type*) [Field k] : Disjoint (U k) (V k) := by
  rw [disjoint_iff, eq_bot_iff]
  intro x hx
  rcases (mem_U_iff k x).mp hx.1 with ⟨a, rfl⟩
  rcases (mem_V_iff k _).mp hx.2 with ⟨b, hab⟩
  have hprod : (a, (0 : k)) = (0, b) := by
    simpa using congrArg snd hab
  have ha : a = 0 := congrArg Prod.fst hprod
  rw [Ideal.mem_bot, ha]
  ext <;> simp

private lemma fst_eq_zero_of_mem_sup (k : Type*) [Field k] {x : A k} (hx : x ∈ U k ⊔ V k) :
    fst x = 0 := by
  rw [Submodule.mem_sup] at hx
  rcases hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rcases (mem_U_iff k x₁).mp hx₁ with ⟨a, rfl⟩
  rcases (mem_V_iff k x₂).mp hx₂ with ⟨b, rfl⟩
  simp

private lemma no_idempotent_proj (k : Type*) [Field k] :
    ¬ ∃ e : A k, IsIdempotentElem e ∧
      (fun x : A k => x * e) '' ((U k ⊔ V k : Ideal (A k)) : Set (A k)) =
        (U k : Set (A k)) := by
  rintro ⟨e, he, himg⟩
  have hfst : fst e * fst e = fst e := by
    simpa using congrArg fst he
  have hmul0 : fst e * (fst e - 1) = 0 := by
    rw [mul_sub, mul_one, hfst, sub_self]
  rcases mul_eq_zero.mp hmul0 with h0 | h1
  · have hu_img : u k ∈ (fun x : A k => x * e) '' ((U k ⊔ V k : Ideal (A k)) : Set (A k)) := by
      rw [himg]
      exact Ideal.subset_span (Set.mem_singleton (u k))
    rcases hu_img with ⟨x, hx, hxe⟩
    have hfx : fst x = 0 := fst_eq_zero_of_mem_sup k hx
    have hx_inr : x = inr (snd x) := by
      ext <;> simp [hfx]
    have he_inr : e = inr (snd e) := by
      ext <;> simp [h0]
    have hzero : x * e = 0 := by
      rw [hx_inr, he_inr, inr_mul_inr]
    exact u_ne_zero k (hxe.symm.trans hzero)
  · have h1' : fst e = 1 := sub_eq_zero.mp h1
    have hv_sup : v k ∈ ((U k ⊔ V k : Ideal (A k)) : Set (A k)) :=
      (le_sup_right : V k ≤ U k ⊔ V k) (Ideal.subset_span (Set.mem_singleton (v k)))
    have hve : v k * e = v k := by
      rw [mul_comm, v, mul_inr_eq, h1']
      simp
    have hvU : v k ∈ U k := by
      have hv_img : v k ∈ (fun x : A k => x * e) '' ((U k ⊔ V k : Ideal (A k)) : Set (A k)) :=
        ⟨v k, hv_sup, hve⟩
      rwa [himg] at hv_img
    rcases (mem_U_iff k (v k)).mp hvU with ⟨c, hc⟩
    have hprod : ((0 : k), (1 : k)) = (c, 0) := by
      simpa [v] using congrArg snd hc
    exact one_ne_zero (congrArg Prod.snd hprod)

end MO419963Proof

theorem OMA.solution : type_of% @OMA.S_mo_419963.main := by
  intro k _
  exact ⟨MO419963Proof.isAtom_U k, MO419963Proof.isAtom_V k,
    MO419963Proof.disjoint_UV k, MO419963Proof.no_idempotent_proj k⟩
