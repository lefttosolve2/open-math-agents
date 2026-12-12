import OMAReductions.R_oeis_a000959_R1

namespace OMA.R_oeis_a000959_R1_H1_R1

open OMA.S_oeis_a000959

def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    let r := 2 ^ (m + 1)
    let w := 2 ^ (m / 2 + 2)
    ∀ q i : ℕ, 2 ≤ q → (q + 1) * w ≤ r + 1 → 1 ≤ i → i + (q + 1) * w ≤ 4 * r + 1 →
      ∃ j < w, ((fun f : ℕ → ℤ => fun n => f (n + w) - f n)^[q] (b 2)) (i + j) % 4 ≠ 0

def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m →
    let r := 2 ^ (m + 1)
    let w := 2 ^ (m / 2 + 2)
    ∀ i : ℕ, 1 ≤ i → i ≤ 3 * r →
      ∃ t : ℕ, w ≤ t ∧ t ≤ min (2 * w) (3 * r / 4) ∧
        4 * w * (∑ j ∈ Finset.range (r - t + 1),
          ((gilbreath (b 2) t (i + j) / 2).toNat - 2)) ≤ r - t

lemma expand_peak (a : ℕ → ℕ) (n v : ℕ)
    (h : ∀ j ≤ n, Nat.dist (a j) (a (j + 1)) = 0 ∨ Nat.dist (a j) (a (j + 1)) = v)
    (he : ∃ j ≤ n, Nat.dist (a j) (a (j + 1)) = v)
    (hb : ∀ j ≤ n + 1, a j ≤ v) :
    (∀ j ≤ n + 1, a j = 0 ∨ a j = v) ∧ ∃ j ≤ n + 1, a j = v := by
  have adj (j : ℕ) (hj : j ≤ n) :
      (a j = 0 ∨ a j = v) ↔ (a (j + 1) = 0 ∨ a (j + 1) = v) := by
    have hh := h j hj
    have hl := hb j (by omega)
    have hr := hb (j + 1) (by omega)
    unfold Nat.dist at hh
    omega
  have same (j : ℕ) (hj : j ≤ n + 1) :
      (a 0 = 0 ∨ a 0 = v) ↔ (a j = 0 ∨ a j = v) := by
    induction j with
    | zero => rfl
    | succ j ih => exact (ih (by omega)).trans (adj j (by omega))
  obtain ⟨q, hq, eq⟩ := he
  have hl := hb q (by omega)
  have hr := hb (q + 1) (by omega)
  unfold Nat.dist at eq
  have hit : ∃ j ≤ n + 1, a j = v := by
    rcases show a q = v ∨ a (q + 1) = v by omega with hv | hv
    · exact ⟨q, by omega, hv⟩
    · exact ⟨q + 1, by omega, hv⟩
  obtain ⟨p, hp, hv⟩ := hit
  exact ⟨fun j hj => (same j hj).mp ((same p hp).mpr (.inr hv)), p, hp, hv⟩

lemma trace_peak (a : ℕ → ℕ → ℕ) (D L : ℕ)
    (step : ∀ t i, a (t + 1) i = Nat.dist (a t i) (a t (i + 1)))
    (nz : ∀ t i, t + i + L ≤ D + 1 → ∃ j < L, a t (i + j) ≠ 0)
    (t i w v c d : ℕ) (ht : t + i + w ≤ D) (hw : w < L)
    (hl : i ≤ c + d) (hr : c ≤ i + w + t + d)
    (vals : ∀ j ≤ w, a t (i + j) = 0 ∨ a t (i + j) = v)
    (hit : ∃ j ≤ w, a t (i + j) = v) :
    ∃ u ≤ D, v ≤ a 0 u ∧ u < c + d + (a 0 u + 1 - v) * L ∧ c < u + d + (a 0 u + 1 - v) * L := by
  induction t generalizing i w v d with
  | zero =>
    obtain ⟨j, hj, hv⟩ := hit
    refine ⟨i + j, by omega, le_of_eq hv.symm, ?_⟩
    rw [hv, show v + 1 - v = 1 by omega, one_mul]
    omega
  | succ t ih =>
    by_cases bounded : ∀ j ≤ w + 1, a t (i + j) ≤ v
    · have edge (j : ℕ) :
          Nat.dist (a t (i + j)) (a t (i + (j + 1))) = a (t + 1) (i + j) := by
        rw [step, Nat.add_assoc]
      have all (j : ℕ) (hj : j ≤ w) :
          Nat.dist (a t (i + j)) (a t (i + (j + 1))) = 0 ∨
          Nat.dist (a t (i + j)) (a t (i + (j + 1))) = v := by
        rw [edge]
        exact vals j hj
      obtain ⟨q, hq, eq⟩ := hit
      obtain ⟨parent, att⟩ := expand_peak (fun j => a t (i + j)) w v all
        ⟨q, hq, (edge q).trans eq⟩ bounded
      by_cases short : w + 1 < L
      · exact ih i (w + 1) v d (by omega) short hl (by omega) parent att
      by_cases left : c ≤ i + w + t + d
      · obtain ⟨j, hj, hpos⟩ := nz t i (by omega)
        exact ih i w v d (by omega) hw hl left (fun k hk => parent k (by omega))
          ⟨j, by omega, (parent j (by omega)).resolve_left hpos⟩
      · obtain ⟨j, hj, hpos⟩ := nz t (i + 1) (by omega)
        have right (k : ℕ) (hk : k ≤ w) :
            a t (i + 1 + k) = 0 ∨ a t (i + 1 + k) = v := by
          rw [show i + 1 + k = i + (k + 1) by omega]
          exact parent (k + 1) (by omega)
        exact ih (i + 1) w v d (by omega) hw (by omega) (by omega) right
          ⟨j, by omega, (right j (by omega)).resolve_left hpos⟩
    · push Not at bounded
      obtain ⟨q, hq, hbig⟩ := bounded
      obtain ⟨u, hu, hv, hleft, hright⟩ :=
        ih (i + q) 0 (a t (i + q)) (d + L) (by omega) (by omega) (by omega) (by omega)
          (by intro j hj; right; rw [show j = 0 by omega, Nat.add_zero]) ⟨0, by omega, rfl⟩
      have charge := Nat.mul_le_mul_right L
        (show a 0 u + 1 - a t (i + q) + 1 ≤ a 0 u + 1 - v by omega)
      rw [Nat.add_mul, Nat.one_mul] at charge
      exact ⟨u, hu, by omega, by omega, by omega⟩

lemma coverage (D : ℕ) (radius : ℕ → ℕ)
    (h : ∀ c ≤ D, ∃ j ≤ D, j < c + radius j ∧ c < j + radius j) :
    D + 1 ≤ 2 * ∑ j ∈ Finset.range (D + 1), radius j := by
  let balls (j : ℕ) := Finset.Ico (j + 1 - radius j) (j + radius j)
  have hs : Finset.range (D + 1) ⊆ (Finset.range (D + 1)).biUnion balls := by
    intro c hc
    obtain ⟨j, hj, hl, hr⟩ := h c (Nat.le_of_lt_succ (Finset.mem_range.mp hc))
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),
      Finset.mem_Ico.mpr ⟨by omega, hr⟩⟩
  calc
    D + 1 = (Finset.range (D + 1)).card := (Finset.card_range _).symm
    _ ≤ ((Finset.range (D + 1)).biUnion balls).card := Finset.card_le_card hs
    _ ≤ ∑ j ∈ Finset.range (D + 1), (balls j).card := Finset.card_biUnion_le
    _ ≤ 2 * ∑ j ∈ Finset.range (D + 1), radius j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      unfold balls
      rw [Nat.card_Ico]
      omega

lemma weighted_bound (a : ℕ → ℕ → ℕ) (D L : ℕ) (hL : 0 < L)
    (step : ∀ t i, a (t + 1) i = Nat.dist (a t i) (a t (i + 1)))
    (nz : ∀ t i, t + i + L ≤ D + 1 → ∃ j < L, a t (i + j) ≠ 0)
    (mass : 2 * L * (∑ j ∈ Finset.range (D + 1), (a 0 j - 2)) ≤ D) :
    a D 0 ≤ 2 := by
  by_contra! high
  have cover (c : ℕ) (hc : c ≤ D) :
      ∃ j ≤ D, j < c + L * (a 0 j - 2) ∧ c < j + L * (a 0 j - 2) := by
    obtain ⟨u, hu, hv, hl, hr⟩ := trace_peak a D L step nz D 0 0 (a D 0) c 0
      (by omega) hL (by omega) (by omega)
      (by intro j hj; right; rw [show j = 0 by omega]) ⟨0, by omega, rfl⟩
    have mono := Nat.mul_le_mul_right L (show a 0 u + 1 - a D 0 ≤ a 0 u - 2 by omega)
    rw [Nat.mul_comm (a 0 u - 2) L] at mono
    exact ⟨u, hu, by omega, by omega⟩
  have bound := coverage D (fun j => L * (a 0 j - 2)) cover
  rw [← Finset.mul_sum, ← Nat.mul_assoc] at bound
  omega

lemma sampled_residue (e q i : ℕ) (hi : 1 ≤ i) :
    gilbreath (b 2) (q * 2 ^ e) i % 4 =
      ((fun f : ℕ → ℤ => fun n => f (n + 2 ^ e) - f n)^[q] (b 2)) i % 4 := by
  induction q generalizing i with
  | zero => simp [gilbreath]
  | succ q ih =>
    rw [Nat.succ_mul, OMA.R_oeis_a000959_R1.dyadic_residue e _ i hi,
      Function.iterate_succ_apply']
    rw [Int.sub_emod, ih (i + 2 ^ e) (hi.trans (Nat.le_add_right i _)), ih i hi, ← Int.sub_emod]

lemma positive_block (test : H1) (m : ℕ) (hm : 3 ≤ m) :
    let r := 2 ^ (m + 1)
    let w := 2 ^ (m / 2 + 2)
    ∀ s i : ℕ, w ≤ s → s + 2 * w ≤ r + 1 → 1 ≤ i → i + s + 2 * w ≤ 4 * r + 1 →
      ∃ j < 2 * w, (gilbreath (b 2) s (i + j) / 2).toNat ≠ 0 := by
  intro r w s i hs hsr hi hb
  have hw : 0 < w := Nat.two_pow_pos _
  let q := s / w + 1
  have hq : 2 ≤ q := by
    have h := (Nat.le_div_iff_mul_le hw).mpr (show 1 * w ≤ s by omega)
    omega
  have jump : s < q * w ∧ q * w ≤ s + w := by
    dsimp [q]
    rw [Nat.succ_mul, Nat.mul_comm (s / w)]
    have h1 := Nat.mod_add_div s w
    have h2 := Nat.mod_lt s hw
    omega
  obtain ⟨p, hp, hn⟩ := test m hm q i hq (by
    change (q + 1) * w ≤ r + 1
    rw [Nat.succ_mul]
    omega) hi (by
    change i + (q + 1) * w ≤ 4 * r + 1
    rw [Nat.succ_mul]
    omega)
  have signal : gilbreath (b 2) (q * w) (i + p) % 4 ≠ 0 := by
    rw [sampled_residue (m / 2 + 2) q _ (by omega)]
    exact hn
  by_contra! zeros
  have null (j : ℕ) (hj : j ≤ 2 * w - 1) :
      0 ≤ gilbreath (b 2) s (i + j) ∧ gilbreath (b 2) s (i + j) ≤ 0 := by
    have h := zeros j (by omega)
    have even := OMA.R_oeis_a000959_R1.tail_parity s (i + j) (by omega)
    rw [if_neg (show s ≠ 0 by omega)] at even
    have pos := OMA.R_oeis_a000959_R1.row_nonneg (b 2) s (i + j) (by omega)
    omega
  have z := OMA.R_oeis_a000959_R1.cone_bounds (b 2) s i (2 * w - 1) 0 null
    (q * w - s) p (by change p < w at hp; omega)
  rw [show s + (q * w - s) = q * w by omega] at z
  omega

lemma half_step (s i : ℕ) (hs : 0 < s) (hi : 0 < i) :
    (gilbreath (b 2) (s + 1) i / 2).toNat =
      Nat.dist (gilbreath (b 2) s i / 2).toNat (gilbreath (b 2) s (i + 1) / 2).toNat := by
  have pl := OMA.R_oeis_a000959_R1.tail_parity s i hi
  have pr := OMA.R_oeis_a000959_R1.tail_parity s (i + 1) (by omega)
  rw [if_neg hs.ne'] at pl pr
  have hl := OMA.R_oeis_a000959_R1.row_nonneg (b 2) s i hs
  have hr := OMA.R_oeis_a000959_R1.row_nonneg (b 2) s (i + 1) hs
  rw [gilbreath]
  rcases le_total (gilbreath (b 2) s i) (gilbreath (b 2) s (i + 1)) with h | h
  · rw [abs_of_nonneg (by omega), Nat.dist_eq_sub_of_le (Int.toNat_le_toNat (by omega)),
      ← Int.toNat_sub'' (by omega) (by omega)]
    apply congrArg Int.toNat
    omega
  · rw [abs_of_nonpos (by omega), Nat.dist_eq_sub_of_le_right (Int.toNat_le_toNat (by omega)),
      ← Int.toNat_sub'' (by omega) (by omega)]
    apply congrArg Int.toNat
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma short_rows (m i : ℕ) (hm : m < 3) (hi : 1 ≤ i) (hb : i ≤ 3 * 2 ^ (m + 1)) :
    gilbreath (b 2) (2 ^ (m + 1)) i ≤ 4 := by
  have h : ∀ m : Fin 3, ∀ i : Fin (3 * 2 ^ (m.val + 1) + 1),
      1 ≤ i.val → gilbreath (b 2) (2 ^ (m.val + 1)) i.val ≤ 4 := by
    decide +kernel
  exact h ⟨m, hm⟩ ⟨i, Nat.lt_succ_of_le hb⟩ hi

theorem main : H1 → H2 → OMA.R_oeis_a000959_R1.H1 := by
  intro test sparse m i r hi hb
  by_cases small : m < 3
  · exact short_rows m i small hi hb
  have hm : 3 ≤ m := by omega
  let w := 2 ^ (m / 2 + 2)
  have hw : 0 < w := Nat.two_pow_pos _
  obtain ⟨t, htw, htr, hmass⟩ := sparse m hm i hi hb
  change w ≤ t at htw
  change t ≤ min (2 * w) (3 * r / 4) at htr
  have ht : t ≤ r := by omega
  let D := r - t
  have hD : t + D = r := Nat.add_sub_of_le ht
  let a := fun s j => (gilbreath (b 2) (t + s) (i + j) / 2).toNat
  have step (s j : ℕ) : a (s + 1) j = Nat.dist (a s j) (a s (j + 1)) := by
    dsimp only [a]
    rw [← Nat.add_assoc t s 1, ← Nat.add_assoc i j 1]
    exact half_step _ _ (by omega) (by omega)
  have nz (s k : ℕ) (h : s + k + 2 * w ≤ D + 1) :
      ∃ j < 2 * w, a s (k + j) ≠ 0 := by
    obtain ⟨j, hj, hn⟩ := positive_block test m hm (t + s) (i + k)
      (by omega) (by change t + s + 2 * w ≤ r + 1; omega) (by omega)
      (by change i + k + (t + s) + 2 * w ≤ 4 * r + 1; omega)
    refine ⟨j, hj, ?_⟩
    dsimp only [a]
    rw [← Nat.add_assoc i k j]
    exact hn
  have mass : 2 * (2 * w) * (∑ j ∈ Finset.range (D + 1), (a 0 j - 2)) ≤ D := by
    rw [← Nat.mul_assoc 2 2 w]
    exact hmass
  have result := weighted_bound a D (2 * w) (by omega) step nz mass
  dsimp only [a, Nat.add_zero] at result
  rw [hD] at result
  have even := OMA.R_oeis_a000959_R1.tail_parity r i hi
  rw [if_neg (show r ≠ 0 by omega)] at even
  omega

end OMA.R_oeis_a000959_R1_H1_R1
