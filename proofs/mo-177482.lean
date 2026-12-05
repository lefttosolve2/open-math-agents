import OMAStatements.S_mo_177482

open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_177482.main := by
  let R (n : ℕ) := rootsOfUnity (2 ^ n) ℂ
  have hm : Monotone R := fun n m hnm => rootsOfUnity_le_of_dvd (pow_dvd_pow 2 hnm)
  let G := ⨆ n, R n
  have hmem (x : ℂˣ) : x ∈ G ↔ ∃ n, x ∈ R n :=
    mem_iSup_of_directed hm.directed_le
  have hin (n : ℕ) : R n ≤ G := le_iSup R n
  refine ⟨G, ?_, ?_⟩
  · by_contra! h
    let n := Nat.card G
    have hcard := Nat.card_le_card_of_injective (inclusion (hin n))
      (inclusion_injective (hin n))
    have : NeZero (2 ^ n : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
    change Nat.card (rootsOfUnity (2 ^ n) ℂ) ≤ n at hcard
    rw [Complex.card_rootsOfUnity] at hcard
    exact (Nat.lt_two_pow_self (n := n)).not_ge hcard
  · have hord (x : G) : ∃ n, orderOf (x : ℂˣ) = 2 ^ n := by
      obtain ⟨m, hm⟩ := (hmem x).mp x.property
      obtain ⟨n, -, hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (orderOf_dvd_of_pow_eq_one ((mem_rootsOfUnity _ _).mp hm))
      exact ⟨n, hn⟩
    have hgen (x : G) {n : ℕ} (hx : orderOf (x : ℂˣ) = 2 ^ n) :
        zpowers (x : ℂˣ) = R n := by
      have : NeZero (2 ^ n : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
      have hprim : IsPrimitiveRoot (x : ℂˣ) (2 ^ n) := by
        rw [← hx]
        exact IsPrimitiveRoot.orderOf _
      exact hprim.zpowers_eq
    intro H K
    by_contra! h
    obtain ⟨x, hx, hxK⟩ : ∃ x, x ∈ H ∧ x ∉ K := by simpa [SetLike.le_def] using h.1
    obtain ⟨y, hy, hyH⟩ : ∃ y, y ∈ K ∧ y ∉ H := by simpa [SetLike.le_def] using h.2
    obtain ⟨n, hn⟩ := hord x
    obtain ⟨m, hm'⟩ := hord y
    have hxy (u v : G) {S : Subgroup G} (hv : v ∈ S)
        (huv : (u : ℂˣ) ∈ zpowers (v : ℂˣ)) : u ∈ S := by
      obtain ⟨i, hi⟩ := huv
      have he : v ^ i = u := Subtype.ext hi
      exact he ▸ S.zpow_mem hv i
    rcases le_total n m with hnm | hmn
    · apply hxK (hxy x y hy ?_)
      rw [hgen y hm']
      apply hm hnm
      rw [← hgen x hn]
      exact mem_zpowers _
    · apply hyH (hxy y x hx ?_)
      rw [hgen x hn]
      apply hm hmn
      rw [← hgen y hm']
      exact mem_zpowers _
