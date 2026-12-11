import OMAStatements.S_oeis_a053336
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

namespace OMA.P_oeis_a053336

open OMA.S_oeis_a053336

private lemma ofD_app (l : List ℕ) (c : ℕ) :
    Nat.ofDigits 10 (l ++ [c]) = Nat.ofDigits 10 l + c * 10 ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [Nat.ofDigits, ih, pow_succ]; ring

private lemma dig_ofD {l : List ℕ} (hl : ∀ d ∈ l, 1 ≤ d ∧ d < 10) :
    Nat.digits 10 (Nat.ofDigits 10 l) = l :=
  Nat.digits_ofDigits 10 (by omega) l (fun d hd => (hl d hd).2)
    (fun h => by have := hl _ (List.getLast_mem h); omega)

private lemma ex_uniq {d₀ d₁ : ℕ} (h0 : 1 ≤ d₀ ∧ d₀ < 10) (h1 : 1 ≤ d₁ ∧ d₁ < 10)
    (hp : d₀ % 2 ≠ d₁ % 2) (n : ℕ) :
    ∃! m, (Nat.digits 10 m).length = n ∧ (∀ d ∈ Nat.digits 10 m, d = d₀ ∨ d = d₁) ∧ 2 ^ n ∣ m := by
  induction n with
  | zero =>
    refine ⟨0, by simp, fun m ⟨hl, _, _⟩ => ?_⟩
    have h := List.eq_nil_of_length_eq_zero hl
    simpa [h] using (Nat.ofDigits_digits 10 m).symm
  | succ n ih =>
    obtain ⟨m₀, ⟨hl₀, hm₀, q, hq⟩, hu₀⟩ := ih
    have h5 : 5 ^ n % 2 = 1 := Nat.odd_iff.mp (Odd.pow ⟨2, rfl⟩)
    have hmod : ∀ x, (q + x * 5 ^ n) % 2 = (q % 2 + x % 2) % 2 := fun x => by
      simp [Nat.add_mod, Nat.mul_mod, h5]
    obtain ⟨c, hc, hce⟩ : ∃ c, (c = d₀ ∨ c = d₁) ∧ (q + c * 5 ^ n) % 2 = 0 := by
      by_cases h : (q + d₀ * 5 ^ n) % 2 = 0
      · exact ⟨d₀, .inl rfl, h⟩
      · exact ⟨d₁, .inr rfl, by have := hmod d₀; have := hmod d₁; omega⟩
    have h10 : 10 ^ n = 2 ^ n * 5 ^ n := by rw [← mul_pow]; rfl
    refine ⟨m₀ + c * 10 ^ n, ?_, fun m ⟨hl, hm, hd⟩ => ?_⟩
    · have hdig : Nat.digits 10 (m₀ + c * 10 ^ n) = Nat.digits 10 m₀ ++ [c] := by
        rw [show m₀ + c * 10 ^ n = Nat.ofDigits 10 (Nat.digits 10 m₀ ++ [c]) by
          rw [ofD_app, Nat.ofDigits_digits, hl₀]]
        exact dig_ofD fun d hd => by
          rcases List.mem_append.mp hd with hd | hd
          · rcases hm₀ d hd with rfl | rfl <;> omega
          · rcases List.mem_singleton.mp hd with rfl; rcases hc with rfl | rfl <;> omega
      refine ⟨by simp [hdig, hl₀], fun d hd => ?_, ?_⟩
      · rcases List.mem_append.mp (hdig ▸ hd) with hd | hd
        · exact hm₀ d hd
        · exact List.mem_singleton.mp hd ▸ hc
      · obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero hce
        exact ⟨r, by rw [hq, h10, show 2 ^ (n + 1) * r = 2 ^ n * (2 * r) by ring, ← hr]; ring⟩
    · have hne : Nat.digits 10 m ≠ [] := by intro h; simp [h] at hl
      set L := (Nat.digits 10 m).dropLast
      set c' := (Nat.digits 10 m).getLast hne
      have hs : Nat.digits 10 m = L ++ [c'] := (List.dropLast_append_getLast hne).symm
      have hLl : L.length = n := by have := congr_arg List.length hs; simp at this; omega
      have hLm : ∀ d ∈ L, d = d₀ ∨ d = d₁ := fun d hd => hm d (hs ▸ List.mem_append_left _ hd)
      have hc' : c' = d₀ ∨ c' = d₁ := hm c' (hs ▸ List.mem_append_right _ (List.mem_singleton_self _))
      have hLd : Nat.digits 10 (Nat.ofDigits 10 L) = L :=
        dig_ofD fun d hd => by rcases hLm d hd with rfl | rfl <;> omega
      have hme : m = Nat.ofDigits 10 L + c' * 10 ^ n := by
        simpa [hs, ofD_app, hLl] using (Nat.ofDigits_digits 10 m).symm
      have hpv : Nat.ofDigits 10 L = m₀ := hu₀ _ ⟨by rw [hLd]; exact hLl, fun d hd => hLm d (hLd ▸ hd),
        (Nat.dvd_add_left ⟨c' * 5 ^ n, by rw [h10]; ring⟩).mp
          (hme ▸ (pow_dvd_pow 2 (Nat.le_succ n)).trans hd)⟩
      have hfac : m = 2 ^ n * (q + c' * 5 ^ n) := by rw [hme, hpv, hq, h10]; ring
      have h2 : 2 ∣ q + c' * 5 ^ n :=
        (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos n)).mp (by rwa [← pow_succ, ← hfac])
      have : c' = c := by
        have := Nat.mod_eq_zero_of_dvd h2; have := hmod c; have := hmod c'
        rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> omega
      rw [hme, hpv, this]

private lemma comp (l : List ℕ) (hl : ∀ d ∈ l, d ≤ 9) :
    Nat.ofDigits 10 l + Nat.ofDigits 10 (l.map (9 - ·)) + 1 = 10 ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have := hl a (.head _)
    have := ih fun d hd => hl d (.tail _ hd)
    simp [Nat.ofDigits, pow_succ]; omega

private lemma prove_a053336 :
    ∀ n : ℕ, 1 ≤ n →
      (∃! m, IsA053336 n m) ∧
      (∃! m, IsA035014 n m) ∧
      (∀ m₁ m₂, IsA053336 n m₁ → IsA035014 n m₂ → m₁ = 10 ^ n - m₂) := by
  intro n hn
  have hu1 := ex_uniq (d₀ := 5) (d₁ := 6) (by omega) (by omega) (by omega) n
  have hu2 := ex_uniq (d₀ := 3) (d₁ := 4) (by omega) (by omega) (by omega) n
  refine ⟨hu1, hu2, fun m₁ m₂ hm₁ ⟨hl₂, hm₂, hd₂⟩ => ?_⟩
  cases hL : Nat.digits 10 m₂ with
  | nil => simp [hL] at hl₂; omega
  | cons d₀ rest =>
    have hm₂e : m₂ = d₀ + 10 * Nat.ofDigits 10 rest := by
      simpa [hL, Nat.ofDigits] using (Nat.ofDigits_digits 10 m₂).symm
    have h2 : 2 ∣ m₂ := (pow_dvd_pow 2 hn).trans hd₂
    have : d₀ = 4 := by rcases hm₂ d₀ (by simp [hL]) with rfl | rfl <;> omega
    subst this
    let L₁ := 6 :: rest.map (9 - ·)
    have hrm : ∀ d ∈ rest, d = 3 ∨ d = 4 := fun d hd => hm₂ d (by simp [hL, hd])
    have hsum : m₂ + Nat.ofDigits 10 L₁ = 10 ^ n := by
      have hc := comp rest fun d hd => by rcases hrm d hd with rfl | rfl <;> omega
      have hlr : rest.length + 1 = n := by simpa [hL] using hl₂
      simp [L₁, Nat.ofDigits] at *; rw [hm₂e, ← hlr, pow_succ]; omega
    have hL₁m : ∀ d ∈ L₁, d = 5 ∨ d = 6 := by
      intro d hd; simp [L₁] at hd
      rcases hd with rfl | ⟨x, hx, rfl⟩
      · exact .inr rfl
      · rcases hrm x hx with rfl | rfl <;> [exact .inr rfl; exact .inl rfl]
    have hL₁d : Nat.digits 10 (Nat.ofDigits 10 L₁) = L₁ :=
      dig_ofD fun d hd => by rcases hL₁m d hd with rfl | rfl <;> omega
    refine hu1.unique hm₁ ?_
    rw [show 10 ^ n - m₂ = Nat.ofDigits 10 L₁ by omega]
    exact ⟨by simp [hL₁d, L₁]; simpa [hL] using hl₂, fun d hd => hL₁m d (hL₁d ▸ hd),
      (Nat.dvd_add_right hd₂).mp (hsum ▸ ⟨5 ^ n, by rw [← mul_pow]; rfl⟩)⟩

end OMA.P_oeis_a053336

theorem OMA.solution : type_of% @OMA.S_oeis_a053336.main :=
  OMA.P_oeis_a053336.prove_a053336
