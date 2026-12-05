import OMAStatements.S_mo_287190
import Mathlib

open OMA.S_mo_287190

private lemma toggle_ok {K : Type*} [Field K] {g : K} {M : ℕ} (hM : 0 < M)
    (hm : ∀ a : ℕ, g ^ (a % M) = g ^ a) (hone : g ^ M = 1) (Z : ℕ → ℕ)
    (hz : ∀ d < M, Z d ≤ M ∧ decode g M (Z d) = 1 + g ^ d)
    (j e : ℕ) (he : e ≤ M) : toggle M Z j e ≤ M ∧
    decode g M (toggle M Z j e) = decode g M e + g ^ j := by
  by_cases eq : e = M
  · subst e
    have hj := Nat.mod_lt j hM
    simp [toggle, decode, hj.ne, hj.le, hm]
  · let d := (j + M - e) % M
    have hd : d < M := Nat.mod_lt _ hM
    have hx : e + (j + M - e) = j + M := by omega
    have hc : g ^ e * (1 + g ^ d) = g ^ e + g ^ j := by
      dsimp [d]; rw [hm, mul_add, mul_one, ← pow_add, hx, pow_add, hone, mul_one]
    obtain ⟨hle, hv⟩ := hz d hd
    have ht : toggle M Z j e = (if Z d = M then M else (e + Z d) % M) := by simp [toggle, eq, d]
    rw [ht]
    by_cases hs : Z d = M
    · have hv' : (0 : K) = 1 + g ^ d := by simpa [hs, decode] using hv
      rw [← hv', mul_zero] at hc
      simp [hs, decode, eq, hc.symm]
    · have hv' : g ^ Z d = 1 + g ^ d := by simpa [decode, hs] using hv
      have hh := Nat.mod_lt (e + Z d) hM
      simp only [if_neg hs, decode, if_neg hh.ne, if_neg eq]
      exact ⟨hh.le, by rw [hm, pow_add, hv', hc]⟩

private lemma all_ok {K : Type*} [Field K] {g b : K} {M e : ℕ} {Z : ℕ → ℕ}
    (he : e < M) (hb : g ^ e = b)
    (hf : ∀ j t, t ≤ M → toggle M Z j t ≤ M ∧ decode g M (toggle M Z j t) = decode g M t + g ^ j)
    (js : List ℕ) : (∀ t ∈ codes M Z e js, t ≤ M) ∧
    (decode g M '' (↑(codes M Z e js) : Set ℕ)) = completions g b js := by
  induction js with
  | nil => simp [codes, completions, decode, he.ne, hb, he.le]
  | cons j js ih =>
    obtain ⟨hl, hm⟩ := ih
    constructor
    · intro t ht
      simp only [codes, Finset.mem_union, Finset.mem_image] at ht
      rcases ht with h | ⟨s, hs, rfl⟩
      · exact hl _ h
      · exact (hf _ _ (hl _ hs)).1
    · ext y
      simp only [codes, completions, ← hm, Set.mem_image, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Set.mem_union]
      constructor
      · rintro ⟨t, ht | ⟨s, hs, rfl⟩, rfl⟩
        · exact Or.inl ⟨_, ht, rfl⟩
        · exact Or.inr ⟨_, ⟨_, hs, rfl⟩, (hf _ _ (hl _ hs)).2.symm⟩
      · rintro (⟨s, hs, rfl⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩)
        · exact ⟨_, Or.inl hs, rfl⟩
        · exact ⟨_, Or.inr ⟨_, hs, rfl⟩, (hf _ _ (hl _ hs)).2⟩

theorem OMA.solution : type_of% @OMA.S_mo_287190.main := by
  intro K _ _ _ N hN hcard g hord M Z hz b e he hb js _ _ lo hi k _ hhi
  have ho : orderOf g = M := hord
  have hp (a : ℕ) : (g : K) ^ (a % M) = (g : K) ^ a := by
    change ((g ^ (a % M) : Kˣ) : K) = ↑(g ^ a)
    rw [← ho, pow_mod_orderOf]
  have hone : (g : K) ^ M = 1 := by
    change ((g ^ M : Kˣ) : K) = 1
    rw [← ho, pow_orderOf_eq_one]; rfl
  obtain ⟨hl, hm⟩ := all_ok he hb (toggle_ok (by omega) hp hone Z hz) js
  rw [Finset.mem_filter, ← hm]
  constructor
  · rintro ⟨hk, h1, h2⟩
    exact ⟨h1, h2, k, hk, by simp [decode, (h2.trans_lt hhi).ne]⟩
  · rintro ⟨h1, h2, t, ht, hv⟩
    have htle := hl t ht
    have hn : t ≠ M := by
      intro ha
      exact (pow_ne_zero k g.ne_zero) (by simpa [decode, ha] using hv.symm)
    have heq : g ^ t = g ^ k := Units.ext (by simpa [decode, hn] using hv)
    have hmod := pow_eq_pow_iff_modEq.mp heq
    rw [ho] at hmod
    change t % M = k % M at hmod
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
    exact ⟨hmod ▸ ht, h1, h2⟩
