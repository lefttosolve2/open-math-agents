import OMAStatements.S_mo_365715
import Mathlib.Tactic

open OMA.S_mo_365715
open Function

namespace OMA.P_mo_365715

variable {X : Type} {d : X → X → ℝ} {s l : ℝ} {T : X → X}

def Converges (d : X → X → ℝ) (u : ℕ → X) (x : X) : Prop :=
  ∀ e > 0, ∃ N : ℕ, ∀ n ≥ N, d (u n) x < e

lemma pow_small (hl : 0 ≤ l) (h1 : l < 1) {C e : ℝ} (hC : 0 ≤ C) (he : 0 < e) :
    ∃ N : ℕ, ∀ n ≥ N, l ^ n * C < e := by
  have hp : 0 < C + 1 := by linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos he hp) h1
  refine ⟨N, fun n hn => ?_⟩
  calc
    l ^ n * C ≤ l ^ N * C :=
      mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hl h1.le hn) hC
    _ ≤ l ^ N * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hl _)
    _ < e := (lt_div_iff₀ hp).mp hN

lemma iter_bound (hl : 0 ≤ l) (hc : ∀ x y, d (T x) (T y) ≤ l * d x y)
    (n : ℕ) (x y : X) : d (T^[n] x) (T^[n] y) ≤ l ^ n * d x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ']
    exact (hc _ _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ih hl)

lemma gap_bound (hs : 1 ≤ s) (hd : ∀ x y, 0 ≤ d x y) (hz : ∀ x, d x x = 0)
    (ht : ∀ x y z, d x z ≤ s * (d x y + d y z))
    (hl : 0 ≤ l) (hsl : s * l < 1) (hc : ∀ x y, d (T x) (T y) ≤ l * d x y)
    (x : X) (m n : ℕ) (hmn : m ≤ n) :
    d (T^[m] x) (T^[n] x) ≤ l ^ m * (s / (1 - s * l) * d x (T x)) := by
  let B := s / (1 - s * l) * d x (T x)
  have hs0 : 0 ≤ s := by linarith
  have hp : 0 < 1 - s * l := sub_pos.mpr hsl
  have hB0 : 0 ≤ B := mul_nonneg (div_nonneg hs0 hp.le) (hd _ _)
  have hB : (1 - s * l) * B = s * d x (T x) := by
    dsimp [B]
    field_simp [ne_of_gt hp]
  have hb (k : ℕ) : d x (T^[k] x) ≤ B := by
    induction k with
    | zero => simpa only [iterate_zero_apply, hz] using hB0
    | succ k ih =>
      rw [iterate_succ_apply']
      calc
        _ ≤ s * (d x (T x) + d (T x) (T (T^[k] x))) := ht _ _ _
        _ ≤ s * (d x (T x) + l * B) := by
          gcongr
          exact (hc _ _).trans (mul_le_mul_of_nonneg_left ih hl)
        _ = B := by nlinarith only [hB]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [iterate_add_apply]
  exact (iter_bound hl hc m x (T^[k] x)).trans (mul_le_mul_of_nonneg_left (hb k) (pow_nonneg hl m))

lemma limit_unique (hs : 0 < s) (hd : ∀ x y, 0 ≤ d x y)
    (hz : ∀ x y, d x y = 0 ↔ x = y) (hy : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ s * (d x y + d y z))
    {u : ℕ → X} {x y : X} (hx : Converges d u x) (hyl : Converges d u y) : x = y := by
  by_contra hn
  have hp := lt_of_le_of_ne (hd x y) (Ne.symm (mt (hz x y).mp hn))
  let e := d x y / (2 * s)
  have he : 0 < e := div_pos hp (by positivity)
  obtain ⟨M, hM⟩ := hx e he
  obtain ⟨N, hN⟩ := hyl e he
  have hlt : d (u (max M N)) x + d (u (max M N)) y < 2 * e := by
    linarith [hM _ (le_max_left M N), hN _ (le_max_right M N)]
  have heq : s * (2 * e) = d x y := by
    dsimp [e]
    field_simp [ne_of_gt hs]
  exact (lt_irrefl (d x y)) (calc
    d x y ≤ s * (d x (u (max M N)) + d (u (max M N)) y) := ht _ _ _
    _ < s * (2 * e) := by rw [hy x]; exact mul_lt_mul_of_pos_left hlt hs
    _ = d x y := heq)

lemma fixed_unique (hd : ∀ x y, 0 ≤ d x y) (hz : ∀ x y, d x y = 0 ↔ x = y)
    (hl : l < 1) (hc : ∀ x y, d (T x) (T y) ≤ l * d x y)
    {x y : X} (hx : T x = x) (hy : T y = y) : x = y := by
  have h := hc x y
  rw [hx, hy] at h
  apply (hz x y).mp
  by_contra hn
  exact (not_le_of_gt (mul_lt_of_lt_one_left (lt_of_le_of_ne (hd x y) (Ne.symm hn)) hl)) h

lemma fixed_small (hs : 1 ≤ s) (hd : ∀ x y, 0 ≤ d x y)
    (hz : ∀ x y, d x y = 0 ↔ x = y) (hy : ∀ x y, d x y = d y x)
    (ht : ∀ x y z, d x z ≤ s * (d x y + d y z))
    (hcomplete : ∀ u : ℕ → X,
      (∀ e > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < e) →
      ∃ x : X, Converges d u x)
    (hl : 0 ≤ l) (hsl : s * l < 1) (hc : ∀ x y, d (T x) (T y) ≤ l * d x y)
    (x : X) : ∃ y, T y = y := by
  have hs0 : 0 ≤ s := by linarith
  have hl1 : l < 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) hl]
  obtain ⟨y, hyl⟩ := hcomplete (fun n => T^[n] x) (by
    intro e he
    obtain ⟨N, hN⟩ := pow_small hl hl1
      (mul_nonneg (div_nonneg hs0 (sub_pos.mpr hsl).le) (hd x (T x))) he
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total m n with h | h
    · exact (gap_bound hs hd (fun a => (hz a a).mpr rfl) ht hl hsl hc x m n h).trans_lt (hN m hm)
    · rw [hy]
      exact (gap_bound hs hd (fun a => (hz a a).mpr rfl) ht hl hsl hc x n m h).trans_lt (hN n hn))
  refine ⟨y, limit_unique (by linarith) hd hz hy ht (u := fun n => T^[n.succ] x) ?_ ?_⟩
  · intro e he
    obtain ⟨N, hN⟩ := hyl e he
    refine ⟨N, fun n hn => ?_⟩
    change d (T^[n.succ] x) (T y) < e
    rw [iterate_succ_apply']
    exact (hc _ _).trans_lt
      ((mul_le_of_le_one_left (hd _ _) hl1.le).trans_lt (hN n hn))
  · intro e he
    obtain ⟨N, hN⟩ := hyl e he
    exact ⟨N, fun n hn => hN _ (hn.trans (Nat.le_succ _))⟩

end OMA.P_mo_365715

open OMA.P_mo_365715

theorem OMA.solution : type_of% @OMA.S_mo_365715.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X d s hs hd hz hy ht hcomplete T l hl hl1 hc x
    have hspos : 0 < s := by linarith
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hspos) hl1
    have hsk : s * l ^ k < 1 := by
      rw [mul_comm]
      exact (lt_div_iff₀ hspos).mp hk
    have hck := fun a b => iter_bound hl hc k a b
    obtain ⟨y, hfy⟩ := fixed_small hs hd hz hy ht hcomplete (pow_nonneg hl k) hsk hck x
    have hlk : l ^ k < 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) (pow_nonneg hl k)]
    have hTy : T y = y := fixed_unique hd hz hlk hck (by
      rw [← iterate_succ_apply, iterate_succ_apply', hfy]) hfy
    refine ⟨y, hTy, fun z hz' => fixed_unique hd hz hl1 hc hz' hTy, ?_⟩
    intro e he
    obtain ⟨N, hN⟩ := pow_small hl hl1 (hd x y) he
    refine ⟨N, fun n hn => ?_⟩
    have h := iter_bound hl hc n x y
    rw [iterate_fixed hTy] at h
    exact h.trans_lt (hN n hn)
  · intro X d s hs hd hz ht T l hl hsl hc
    constructor
    · intro x m n hmn
      calc
        _ ≤ l ^ m * (s / (1 - s * l) * d x (T x)) := gap_bound hs hd hz ht hl hsl hc x m n hmn
        _ = _ := by ring
    · intro x y hy m
      have h := iter_bound hl hc m x y
      rwa [iterate_fixed hy] at h
  · dsimp only
    refine ⟨fun x y => sq_nonneg _, fun x y => ?_, fun x y => by ring, ?_, ?_⟩
    · simp [sub_eq_zero]
    · intro x y z
      nlinarith [sq_nonneg (x - 2 * y + z)]
    · intro s hs
      norm_num
      linarith
  · intro X d s hs hd hz hy ht u x y hx hyl
    exact limit_unique hs hd hz hy ht hx hyl
  · intros
    ring
  · intros
    intro h
    linarith
