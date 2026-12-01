import OMAReductions.R_OeisA4290_conjecture_R2

-- Step OeisA4290.conjecture.R2.H1: hypothesis H1 of reduction OeisA4290.conjecture.R2
-- Credit: @benfavre
-- H1 := ∀ k : ℕ, OeisA4290.a (10 ^ k - 1) = (10 ^ (9 * k) - 1) / 9

namespace OMA.A4290H1

/-- Digit list folded into `k` residue classes of positions, starting at position `o`. -/
def fold (k : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => 0
  | d :: L, o => d * 10 ^ (o % k) + fold k L (o + 1)

theorem pow_modEq (k o : ℕ) : 10 ^ o ≡ 10 ^ (o % k) [MOD 10 ^ k - 1] := by
  have h1 : 10 ^ k ≡ 1 [MOD 10 ^ k - 1] := by
    have : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by norm_num)
    exact ((Nat.modEq_iff_dvd' this).mpr dvd_rfl).symm
  have h2 := (h1.pow (o / k)).mul_right (10 ^ (o % k))
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at h2
  exact h2

theorem fold_modEq (k : ℕ) (L : List ℕ) (o : ℕ) :
    10 ^ o * Nat.ofDigits 10 L ≡ fold k L o [MOD 10 ^ k - 1] := by
  induction L generalizing o with
  | nil => simp [fold, Nat.ofDigits, Nat.ModEq]
  | cons d L ih =>
    rw [Nat.ofDigits_cons, fold]
    have e : 10 ^ o * (d + 10 * Nat.ofDigits 10 L)
        = d * 10 ^ o + 10 ^ (o + 1) * Nat.ofDigits 10 L := by ring
    rw [e]
    exact ((pow_modEq k o).mul_left d).add (ih (o + 1))

theorem fold_rep_le (k : ℕ) : ∀ (n : ℕ) (L : List ℕ) (o : ℕ), (∀ d ∈ L, d ≤ 1) →
    L.length ≤ n →
    fold k L o ≤ fold k (List.replicate n 1) o ∧
      (L ≠ List.replicate n 1 → fold k L o < fold k (List.replicate n 1) o)
  | 0, L, o, _, hl => by
      have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      simp
  | n + 1, [], o, _, _ => by
      simp only [List.replicate_succ, fold]
      have : 0 < 10 ^ (o % k) := by positivity
      refine ⟨Nat.zero_le _, fun _ => ?_⟩
      omega
  | n + 1, d :: L, o, hd, hl => by
      simp only [List.replicate_succ, fold]
      have hd1 : d ≤ 1 := hd d (by simp)
      have ih := fold_rep_le k n L (o + 1) (fun x hx => hd x (by simp [hx]))
        (by simp at hl; omega)
      have : 0 < 10 ^ (o % k) := by positivity
      interval_cases d
      · omega
      · refine ⟨by omega, fun hne => ?_⟩
        have hne' : L ≠ List.replicate n 1 := by
          intro h
          exact hne (by rw [h])
        have := ih.2 hne'
        omega

theorem fold_rep (k n o : ℕ) :
    fold k (List.replicate n 1) o = ∑ i ∈ Finset.range n, 10 ^ ((o + i) % k) := by
  induction n generalizing o with
  | zero => simp [fold]
  | succ n ih =>
    rw [List.replicate_succ, fold, ih, Finset.sum_range_succ']
    simp only [one_mul, add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring_nf

theorem sum_mod (k q : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (q * k), f (i % k) = q * ∑ i ∈ Finset.range k, f i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.succ_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Nat.mul_comm q k, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

theorem geom (k : ℕ) : (∑ i ∈ Finset.range k, 10 ^ i) * 9 + 1 = 10 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

theorem ofDigits_rep (n : ℕ) : 9 * Nat.ofDigits 10 (List.replicate n 1) + 1 = 10 ^ n := by
  induction n with
  | zero => simp [Nat.ofDigits]
  | succ n ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, pow_succ]
    linarith

theorem fold_zero (k : ℕ) (L : List ℕ) (o : ℕ) (h : fold k L o = 0) :
    Nat.ofDigits 10 L = 0 := by
  induction L generalizing o with
  | nil => rfl
  | cons d L ih =>
    simp only [fold] at h
    have hp : 0 < 10 ^ (o % k) := by positivity
    have hd : d = 0 := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · exact h0
      · have := Nat.mul_pos h0 hp
        omega
    have := ih (o + 1) (by omega)
    simp [Nat.ofDigits_cons, hd, this]

end OMA.A4290H1

open OMA.A4290H1 in
theorem OMA.solution : OMA.R_OeisA4290_conjecture_R2.H1 := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using OeisA4290.a_0
  have hrep9 : 9 * Nat.ofDigits 10 (List.replicate (9 * k) 1) + 1 = 10 ^ (9 * k) :=
    ofDigits_rep _
  have hR : (10 ^ (9 * k) - 1) / 9 = Nat.ofDigits 10 (List.replicate (9 * k) 1) := by
    omega
  rw [hR]
  have hgeom := geom k
  have hfoldrep : fold k (List.replicate (9 * k) 1) 0 = 10 ^ k - 1 := by
    rw [fold_rep]
    simp only [zero_add]
    have := sum_mod k 9 (fun i => 10 ^ i)
    rw [this]
    omega
  have h10 : 10 ≤ 10 ^ (9 * k) := Nat.le_self_pow (by omega) 10
  unfold OeisA4290.a
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨by omega, ?_, ?_⟩
    · have := fold_modEq k (List.replicate (9 * k) 1) 0
      rw [pow_zero, one_mul, hfoldrep] at this
      exact Nat.modEq_zero_iff_dvd.mp (this.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    · intro d hd
      rw [Nat.digits_ofDigits 10 (by norm_num) _
        (fun l hl => by rw [List.eq_of_mem_replicate hl]; norm_num)
        (fun h => by rw [List.eq_of_mem_replicate (List.getLast_mem h)]; norm_num)] at hd
      right
      exact List.eq_of_mem_replicate hd
  · rintro m ⟨hm0, hdvd, hdig⟩
    by_contra hlt
    push Not at hlt
    have hL : Nat.ofDigits 10 (Nat.digits 10 m) = m := Nat.ofDigits_digits 10 m
    have hlen : (Nat.digits 10 m).length ≤ 9 * k := by
      rw [Nat.digits_length_le_iff (by norm_num)]
      omega
    have hb : ∀ d ∈ Nat.digits 10 m, d ≤ 1 := fun d hd => by
      rcases hdig d hd with h | h <;> omega
    have hne : Nat.digits 10 m ≠ List.replicate (9 * k) 1 := by
      intro h
      rw [h] at hL
      omega
    have h1 := (fold_rep_le k (9 * k) _ 0 hb hlen).2 hne
    rw [hfoldrep] at h1
    have h2 := fold_modEq k (Nat.digits 10 m) 0
    rw [pow_zero, one_mul, hL] at h2
    have h3 : 10 ^ k - 1 ∣ fold k (Nat.digits 10 m) 0 :=
      Nat.modEq_zero_iff_dvd.mp (h2.symm.trans (Nat.modEq_zero_iff_dvd.mpr hdvd))
    have h4 := Nat.eq_zero_of_dvd_of_lt h3 h1
    have h5 := fold_zero k _ 0 h4
    rw [hL] at h5
    omega
