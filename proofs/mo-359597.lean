import OMAStatements.S_mo_359597
import Mathlib

/-! Every coin is at least `1`, so a sum `t` of exactly `i` coins has `i ≤ t`, and unfolding the
recursion of `minTerms` along the list gives `minTerms t ≤ i`. Conversely a minimal
representation of `t` (with `minTerms t` coins) can be lengthened one coin at a time while its
length is below `t`: some coin `a ≥ 2` is present, and with `p` the least prime factor of `a`
and `a = p * m`, both `m` and `(p - 1) * m` are smaller `(k + 1)`-smooth numbers summing to `a`. -/

open OMA.S_mo_359597

private theorem coin_pos {k n a : ℕ} (h : a ∈ coins k n) : 1 ≤ a := by
  simp only [coins, Finset.mem_filter, Finset.mem_range] at h
  exact Nat.pos_of_ne_zero (Nat.mem_smoothNumbers.1 h.2).1

private theorem minTerms_le (k n : ℕ) : ∀ L : List ℕ, (∀ a ∈ L, a ∈ coins k n) →
    minTerms k n L.sum ≤ L.length
  | [], _ => by
    rw [List.sum_nil, minTerms]
    simp
  | c :: L, h => by
    have hc := coin_pos (h c (by simp))
    have ih := minTerms_le k n L (fun a ha => h a (by simp [ha]))
    obtain ⟨t, ht⟩ : ∃ t, (c :: L).sum = t + 1 := ⟨c + L.sum - 1, by simp; omega⟩
    rw [ht, minTerms]
    have hj : L.sum < t + 1 := by simp at ht; omega
    refine (Finset.inf_le (Finset.mem_univ (⟨L.sum, hj⟩ : Fin (t + 1)))).trans ?_
    have e : t + 1 - L.sum = c := by simp at ht; omega
    simp only [e, h c (by simp), if_true, List.length_cons, Nat.cast_add, Nat.cast_one]
    gcongr

private theorem exists_rep (k n : ℕ) : ∀ t, minTerms k n t ≠ ⊤ →
    ∃ L : List ℕ, (∀ a ∈ L, a ∈ coins k n) ∧ (L.length : ℕ∞) = minTerms k n t ∧ L.sum = t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro hne
  cases t with
  | zero => exact ⟨[], by simp, by rw [minTerms]; simp, rfl⟩
  | succ t =>
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf (Finset.univ : Finset (Fin (t + 1)))
      Finset.univ_nonempty
      (fun j : Fin (t + 1) => if t + 1 - j.val ∈ coins k n then minTerms k n j.val + 1 else ⊤)
    rw [minTerms, hj] at hne ⊢
    by_cases hc : t + 1 - j.val ∈ coins k n
    · simp only [hc, if_true] at hne ⊢
      have hne' : minTerms k n j.val ≠ ⊤ := fun h => hne (by rw [h]; rfl)
      obtain ⟨L, hL, hlen, hsum⟩ := ih j.val j.isLt hne'
      refine ⟨(t + 1 - j.val) :: L, ?_, ?_, ?_⟩
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact hc
        · exact hL a ha
      · simp only [List.length_cons, Nat.cast_add, Nat.cast_one, hlen]
      · simp only [List.sum_cons, hsum]
        have := j.isLt
        omega
    · simp only [hc, if_false] at hne
      exact absurd rfl hne

private theorem split (k n : ℕ) (L : List ℕ) (hL : ∀ a ∈ L, a ∈ coins k n)
    (hlt : L.length < L.sum) :
    ∃ L' : List ℕ, (∀ a ∈ L', a ∈ coins k n) ∧ L'.length = L.length + 1 ∧ L'.sum = L.sum := by
  obtain ⟨a, haL, ha2⟩ : ∃ a ∈ L, 2 ≤ a := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ a ∈ L, a = 1 := fun a ha => by
      have := coin_pos (hL a ha); have := hcon a ha; omega
    have : L.sum = L.length := by
      rw [List.eq_replicate_iff.2 ⟨rfl, h1⟩]; simp
    omega
  have hac := hL a haL
  simp only [coins, Finset.mem_filter, Finset.mem_range] at hac
  have hp : a.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨m, hm⟩ : a.minFac ∣ a := Nat.minFac_dvd a
  have hp2 := hp.two_le
  have hm1 : 1 ≤ m := by
    rcases m with _ | m
    · simp at hm; omega
    · omega
  have hpk : a.minFac < k + 1 := (Nat.mem_smoothNumbers'.1 hac.2) _ hp (Nat.minFac_dvd a)
  have hmS : m ∈ Nat.smoothNumbers (k + 1) :=
    Nat.mem_smoothNumbers_of_dvd hac.2 (Dvd.intro_left _ hm.symm)
  have hp1S : a.minFac - 1 ∈ Nat.smoothNumbers (k + 1) :=
    Nat.mem_smoothNumbers_of_lt (by omega) (by omega)
  have hqS := Nat.mul_mem_smoothNumbers hp1S hmS
  have e : m + (a.minFac - 1) * m = a := by
    rw [Nat.sub_mul, one_mul]
    have : m ≤ a.minFac * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  have hq1 : 1 ≤ (a.minFac - 1) * m := Nat.mul_pos (by omega) (by omega)
  refine ⟨m :: ((a.minFac - 1) * m) :: L.erase a, ?_, ?_, ?_⟩
  · intro b hb
    simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | hb
    · simp only [coins, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hmS⟩
    · simp only [coins, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hqS⟩
    · exact hL b (List.mem_of_mem_erase hb)
  · simp only [List.length_cons, List.length_erase_of_mem haL]
    have := List.length_pos_of_mem haL
    omega
  · have := List.sum_erase haL
    simp only [List.sum_cons]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_359597.main := by
  intro k n i
  unfold sumsetBelow
  congr 1
  ext t
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨L, hL, hlen, hsum⟩
    refine ⟨?_, ?_⟩
    · have := minTerms_le k n L hL
      rw [hsum, hlen] at this
      exact this
    · rw [← hlen, ← hsum]
      exact List.length_le_sum_of_one_le L (fun a ha => coin_pos (hL a ha))
  · rintro ⟨h1, h2⟩
    have hne : minTerms k n t ≠ ⊤ := ne_top_of_le_ne_top (by simp) h1
    obtain ⟨L, hL, hlen, hsum⟩ := exists_rep k n t hne
    have hli : L.length ≤ i := by
      rw [← hlen] at h1
      exact_mod_cast h1
    have grow : ∀ d, ∀ L : List ℕ, (∀ a ∈ L, a ∈ coins k n) → L.sum = t →
        L.length + d = i → represented k n i t := by
      intro d
      induction d with
      | zero => intro L hL hs hl; exact ⟨L, hL, by omega, hs⟩
      | succ d ih =>
        intro L hL hs hl
        obtain ⟨L', hL', hl', hs'⟩ := split k n L hL (by omega)
        exact ih L' hL' (by rw [hs', hs]) (by omega)
    exact grow (i - L.length) L hL hsum (by omega)
