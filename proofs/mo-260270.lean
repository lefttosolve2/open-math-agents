import OMAStatements.S_mo_260270
import Mathlib

theorem OMA.inv260270 {G : Type} [Group G] (P : Subgroup G) :
    ∀ k : ℕ, ∀ w : G, w ∈ P → (∀ y ∈ P, w * y = y * w) → w ≠ 1 → w ^ 2 ^ k = 1 →
      ∃ z : G, z ∈ P ∧ (∀ y ∈ P, z * y = y * z) ∧ z ≠ 1 ∧ z ^ 2 = 1 := by
  intro k
  induction k with
  | zero =>
    intro w _ _ hne h1
    rw [pow_zero, pow_one] at h1
    exact absurd h1 hne
  | succ k ih =>
    intro w hwP hwc hne h1
    by_cases h2 : w ^ 2 = 1
    · exact ⟨w, hwP, hwc, hne, h2⟩
    · refine ih (w ^ 2) (P.pow_mem hwP 2) ?_ h2 ?_
      · intro y hy
        exact (Commute.pow_left (show Commute w y from hwc y hy) 2).eq
      · rw [← pow_mul, ← pow_succ']
        exact h1

theorem OMA.sub260270 {G : Type} [Group G] (P : Subgroup G) :
    ∃ E : Subgroup G, ∀ x, x ∈ E ↔ (x ∈ P ∧ (∀ y ∈ P, x * y = y * x) ∧ x ^ 2 = 1) := by
  refine ⟨{ carrier := {x | x ∈ P ∧ (∀ y ∈ P, x * y = y * x) ∧ x ^ 2 = 1}
            mul_mem' := ?_
            one_mem' := ⟨P.one_mem, fun y _ => by rw [one_mul, mul_one], one_pow 2⟩
            inv_mem' := ?_ }, fun x => Iff.rfl⟩
  · rintro a b ⟨haP, hac, ha2⟩ ⟨hbP, hbc, hb2⟩
    refine ⟨P.mul_mem haP hbP, ?_, ?_⟩
    · intro y hy
      exact ((show Commute a y from hac y hy).mul_left (show Commute b y from hbc y hy)).eq
    · have hab : Commute a b := hac b hbP
      rw [hab.mul_pow, ha2, hb2, one_mul]
  · rintro a ⟨haP, hac, ha2⟩
    refine ⟨P.inv_mem haP, ?_, ?_⟩
    · intro y hy
      exact ((show Commute a y from hac y hy).inv_left).eq
    · rw [inv_pow, ha2, inv_one]

theorem OMA.solution : type_of% @OMA.S_mo_260270.main := by
  intro G _ _ g
  constructor
  · rintro ⟨P, hPne, hP2, hg⟩
    have hgn := Subgroup.mem_normalizer_iff.1 hg
    haveI : Nontrivial ↥P := (Subgroup.nontrivial_iff_ne_bot P).2 hPne
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI := hP2.center_nontrivial
    obtain ⟨z0, hz0⟩ := exists_ne (1 : Subgroup.center ↥P)
    obtain ⟨k, hk⟩ := hP2 z0.1
    have hc0 : ∀ y ∈ P, ((z0.1 : ↥P) : G) * y = y * ((z0.1 : ↥P) : G) := by
      intro y hy
      have h := Subgroup.mem_center_iff.1 z0.2 ⟨y, hy⟩
      exact (congrArg Subtype.val h).symm
    have hne0 : ((z0.1 : ↥P) : G) ≠ 1 := by
      intro h
      apply hz0
      apply Subtype.ext
      apply Subtype.ext
      exact h
    have hk0 : ((z0.1 : ↥P) : G) ^ 2 ^ k = 1 := by
      have h := congrArg Subtype.val hk
      simpa using h
    obtain ⟨z, hzP, hzc, hzne, hz2⟩ := OMA.inv260270 P k _ z0.1.2 hc0 hne0 hk0
    obtain ⟨E, hE⟩ := OMA.sub260270 P
    refine ⟨E, ?_, fun x hx => ((hE x).1 hx).2.2, ?_⟩
    · intro h
      have hz : z ∈ E := (hE z).2 ⟨hzP, hzc, hz2⟩
      rw [h, Subgroup.mem_bot] at hz
      exact hzne hz
    · refine Subgroup.mem_normalizer_iff.2 fun x => ?_
      show x ∈ E ↔ g * x * g⁻¹ ∈ E
      rw [hE, hE]
      constructor
      · rintro ⟨hxP, hxc, hx2⟩
        refine ⟨(hgn x).1 hxP, ?_, ?_⟩
        · intro y hy
          have e : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
          have hy' : g⁻¹ * y * g ∈ P := (hgn _).2 (by rw [e]; exact hy)
          have h := hxc _ hy'
          calc g * x * g⁻¹ * y = g * (x * (g⁻¹ * y * g)) * g⁻¹ := by group
            _ = g * (g⁻¹ * y * g * x) * g⁻¹ := by rw [h]
            _ = y * (g * x * g⁻¹) := by group
        · rw [conj_pow, hx2, mul_one, mul_inv_cancel]
      · rintro ⟨hcP, hcc, hc2⟩
        refine ⟨(hgn x).2 hcP, ?_, ?_⟩
        · intro y hy
          have hy' : g * y * g⁻¹ ∈ P := (hgn y).1 hy
          have h := hcc _ hy'
          have h2 : g * (x * y) * g⁻¹ = g * (y * x) * g⁻¹ := by
            calc g * (x * y) * g⁻¹ = g * x * g⁻¹ * (g * y * g⁻¹) := by group
              _ = g * y * g⁻¹ * (g * x * g⁻¹) := h
              _ = g * (y * x) * g⁻¹ := by group
          exact mul_left_cancel (mul_right_cancel h2)
        · rw [conj_pow] at hc2
          have e : x ^ 2 = g⁻¹ * (g * x ^ 2 * g⁻¹) * g := by group
          rw [e, hc2]
          group
  · rintro ⟨E, hEne, hE2, hg⟩
    refine ⟨E, hEne, ?_, hg⟩
    intro x
    refine ⟨1, Subtype.ext ?_⟩
    have h := hE2 x.1 x.2
    simpa using h
