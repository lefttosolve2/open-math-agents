import OMAStatements.S_oeis_a298791
import Mathlib

open OMA.S_oeis_a298791
open PowerSeries

namespace P298791

/-! ### Step 1: Closed-form graph distance from the tetravalent root `(0, 0)` -/

def mTetra (y : ℤ) : ℤ :=
  if 0 < y then (y - 1) / 2
  else if y < 0 then (-y) / 2
  else 0

def hCost (dx m : ℤ) : ℤ :=
  if m ≤ |dx| then |dx| else m + ((m - dx) % 2)

def dTetraZ (v : ℤ × ℤ) : ℤ :=
  |v.2| + hCost v.1 (mTetra v.2)

lemma mTetra_nonneg (y : ℤ) : 0 ≤ mTetra y := by
  unfold mTetra; split_ifs <;> omega

lemma hCost_nonneg (dx m : ℤ) (hm : 0 ≤ m) : 0 ≤ hCost dx m := by
  unfold hCost; split_ifs <;> omega

lemma dTetraZ_nonneg (v : ℤ × ℤ) : 0 ≤ dTetraZ v := by
  unfold dTetraZ
  have := hCost_nonneg v.1 (mTetra v.2) (mTetra_nonneg v.2)
  have := abs_nonneg v.2
  omega

def dTetra (v : ℤ × ℤ) : ℕ := (dTetraZ v).toNat

lemma dTetra_coe (v : ℤ × ℤ) : (dTetra v : ℤ) = dTetraZ v :=
  Int.toNat_of_nonneg (dTetraZ_nonneg v)

lemma dTetraZ_root : dTetraZ (0, 0) = 0 := by
  simp [dTetraZ, mTetra, hCost]

lemma dTetraZ_eq_zero_iff (v : ℤ × ℤ) : dTetraZ v = 0 ↔ v = (0, 0) := by
  constructor
  · intro h
    unfold dTetraZ at h
    have hm := mTetra_nonneg v.2
    have hh := hCost_nonneg v.1 (mTetra v.2) hm
    have hab := abs_nonneg v.2
    have hy : v.2 = 0 := abs_eq_zero.mp (by omega)
    have h0 : hCost v.1 (mTetra 0) = 0 := by rw [hy, abs_zero, zero_add] at h; exact h
    simp only [mTetra, lt_irrefl, ite_false, hCost] at h0
    have hx : v.1 = 0 := by
      rcases abs_cases v.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at h0 <;> split_ifs at h0 <;> omega
    exact Prod.ext hx hy
  · rintro rfl; exact dTetraZ_root

lemma hCost_step_x (dx m : ℤ) (hm : 0 ≤ m) :
    hCost (dx + 1) m ≤ hCost dx m + 1 ∧ hCost (dx - 1) m ≤ hCost dx m + 1 := by
  unfold hCost
  constructor
  · rcases abs_cases dx with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (dx + 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rw [h1, h2] <;> split_ifs <;> omega
  · rcases abs_cases dx with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (dx - 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rw [h1, h2] <;> split_ifs <;> omega

lemma hCost_step_m (dx m : ℤ) (_hm : 0 ≤ m) :
    hCost dx (m + 1) ≤ hCost dx m + 2 ∧ hCost dx m ≤ hCost dx (m + 1) + 1 := by
  unfold hCost
  constructor <;> split_ifs <;> omega

lemma hCost_diff_parity_up (dx m : ℤ) (hm : 0 ≤ m) (hpar : (m - dx) % 2 = 1) :
    hCost dx (m + 1) ≤ hCost dx m := by
  unfold hCost
  rcases abs_cases dx with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> split_ifs <;> omega

lemma dTetraZ_lip {u v : ℤ × ℤ} (h : beyGraph.Adj u v) : dTetraZ v ≤ dTetraZ u + 1 := by
  have habs_step : ∀ a : ℤ, |a + 1| ≤ |a| + 1 ∧ |a| ≤ |a + 1| + 1 := fun a => by
    rcases abs_cases a with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (a + 1) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h1, h2] <;> omega
  rcases h with ⟨hy, hx | hx⟩ | ⟨hx, ⟨hy, he⟩ | ⟨hy, he⟩⟩
  · unfold dTetraZ; rw [← hy, hx]
    have := (hCost_step_x u.1 (mTetra u.2) (mTetra_nonneg u.2)).1; omega
  · unfold dTetraZ; rw [← hy, show v.1 = u.1 - 1 by omega]
    have := (hCost_step_x u.1 (mTetra u.2) (mTetra_nonneg u.2)).2; omega
  · unfold dTetraZ; rw [← hx, hy]
    have hab := (habs_step u.2).1
    rcases he with ⟨k, hk⟩ | ⟨k, hk, ⟨r, hr⟩⟩
    · have hm : mTetra (u.2 + 1) = mTetra u.2 := by unfold mTetra; omega
      rw [hm]; omega
    · by_cases hk1 : 1 ≤ k
      · have hm1 : mTetra u.2 = k - 1 := by unfold mTetra; omega
        have hm2 : mTetra (u.2 + 1) = k := by unfold mTetra; omega
        rw [hm1, hm2]
        have hpar : ((k - 1) - u.1) % 2 = 1 := by omega
        have hup := hCost_diff_parity_up u.1 (k - 1) (by omega) hpar
        rw [show k - 1 + 1 = k by omega] at hup
        omega
      · by_cases hk0 : k = 0
        · have hm1 : mTetra u.2 = 0 := by unfold mTetra; omega
          have hm2 : mTetra (u.2 + 1) = 0 := by unfold mTetra; omega
          rw [hm1, hm2]; omega
        · have hm1 : mTetra u.2 = -k := by unfold mTetra; omega
          have hm2 : mTetra (u.2 + 1) = -k - 1 := by unfold mTetra; omega
          rw [hm1, hm2]
          have hst := (hCost_step_m u.1 (-k - 1) (by omega)).2
          rw [show -k - 1 + 1 = -k by omega] at hst
          have hab2 : |u.2 + 1| = |u.2| - 1 := by
            rw [abs_of_neg (show u.2 < 0 by omega), abs_of_neg (show u.2 + 1 < 0 by omega)]; omega
          omega
  · unfold dTetraZ; rw [hx, hy]
    have hab := (habs_step v.2).2
    rcases he with ⟨k, hk⟩ | ⟨k, hk, ⟨r, hr⟩⟩
    · have hm : mTetra (v.2 + 1) = mTetra v.2 := by unfold mTetra; omega
      rw [hm]; omega
    · by_cases hk1 : 1 ≤ k
      · have hm1 : mTetra v.2 = k - 1 := by unfold mTetra; omega
        have hm2 : mTetra (v.2 + 1) = k := by unfold mTetra; omega
        rw [hm1, hm2]
        have hst := (hCost_step_m v.1 (k - 1) (by omega)).2
        rw [show k - 1 + 1 = k by omega] at hst
        have hab2 : |v.2| = |v.2 + 1| - 1 := by
          rw [abs_of_nonneg (show 0 ≤ v.2 by omega), abs_of_pos (show 0 < v.2 + 1 by omega)]; omega
        omega
      · by_cases hk0 : k = 0
        · have hm1 : mTetra v.2 = 0 := by unfold mTetra; omega
          have hm2 : mTetra (v.2 + 1) = 0 := by unfold mTetra; omega
          rw [hm1, hm2]; omega
        · have hm1 : mTetra v.2 = -k := by unfold mTetra; omega
          have hm2 : mTetra (v.2 + 1) = -k - 1 := by unfold mTetra; omega
          rw [hm1, hm2]
          have hpar : ((-k - 1) - v.1) % 2 = 1 := by omega
          have hup := hCost_diff_parity_up v.1 (-k - 1) (by omega) hpar
          rw [show -k - 1 + 1 = -k by omega] at hup
          omega

lemma dTetra_le_walk_length {u v : ℤ × ℤ} (p : beyGraph.Walk u v) :
    dTetraZ v ≤ dTetraZ u + (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hstep := dTetraZ_lip hab
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

lemma exists_prev_neighbor (v : ℤ × ℤ) (hv : v ≠ (0, 0)) :
    ∃ u : ℤ × ℤ, beyGraph.Adj u v ∧ dTetraZ u = dTetraZ v - 1 := by
  rcases v with ⟨x, y⟩
  by_cases hy0 : y = 0
  · subst hy0
    have hne : x ≠ 0 := fun hx => hv (Prod.ext hx rfl)
    by_cases hgt : 0 < x
    · refine ⟨(x - 1, 0), Or.inl ⟨rfl, Or.inl (by omega)⟩, ?_⟩
      simp only [dTetraZ, mTetra, lt_irrefl, ite_false, hCost]
      rw [abs_of_pos hgt, abs_of_nonneg (show 0 ≤ x - 1 by omega)]; split_ifs <;> omega
    · refine ⟨(x + 1, 0), Or.inl ⟨rfl, Or.inr (by omega)⟩, ?_⟩
      simp only [dTetraZ, mTetra, lt_irrefl, ite_false, hCost]
      rw [abs_of_neg (show x < 0 by omega), abs_of_nonpos (show x + 1 ≤ 0 by omega)]; split_ifs <;> omega
  · by_cases hypos : 0 < y
    · by_cases hyeven : y % 2 = 0
      · refine ⟨(x, y - 1), Or.inr ⟨rfl, Or.inl ⟨by omega, Or.inl ⟨(y - 2) / 2, by omega⟩⟩⟩, ?_⟩
        have hm : mTetra (y - 1) = mTetra y := by unfold mTetra; omega
        unfold dTetraZ; dsimp only; rw [hm, abs_of_pos hypos, abs_of_nonneg (show 0 ≤ y - 1 by omega)]; omega
      · -- y = 2k + 1, k ≥ 0
        set k := (y - 1) / 2
        by_cases hk0 : k = 0
        · -- y = 1: mTetra 1 = 0, mTetra 0 = 0
          by_cases hpar : x % 2 = 0
          · refine ⟨(x, 0), Or.inr ⟨rfl, Or.inl ⟨by omega, Or.inr ⟨0, by omega, ⟨x / 2, by omega⟩⟩⟩⟩, ?_⟩
            have hm1 : mTetra y = 0 := by unfold mTetra; omega
            have hm2 : mTetra 0 = 0 := by unfold mTetra; omega
            unfold dTetraZ; dsimp only; rw [hm1, hm2, abs_of_pos hypos, abs_zero]; omega
          · by_cases hxpos : 0 < x
            · refine ⟨(x - 1, y), Or.inl ⟨rfl, Or.inl (by omega)⟩, ?_⟩
              have hm1 : mTetra y = 0 := by unfold mTetra; omega
              unfold dTetraZ; dsimp only; rw [hm1]; unfold hCost
              rw [abs_of_pos hxpos, abs_of_nonneg (show 0 ≤ x - 1 by omega)]; split_ifs <;> omega
            · refine ⟨(x + 1, y), Or.inl ⟨rfl, Or.inr (by omega)⟩, ?_⟩
              have hm1 : mTetra y = 0 := by unfold mTetra; omega
              unfold dTetraZ; dsimp only; rw [hm1]; unfold hCost
              rw [abs_of_neg (show x < 0 by omega), abs_of_nonpos (show x + 1 ≤ 0 by omega)]; split_ifs <;> omega
        · -- k ≥ 1: mTetra y = k, mTetra (y - 1) = k - 1
          have hm_y : mTetra y = k := by unfold mTetra; omega
          have hm_ym : mTetra (y - 1) = k - 1 := by unfold mTetra; omega
          by_cases hpar : (x - k) % 2 = 0
          · refine ⟨(x, y - 1), Or.inr ⟨rfl, Or.inl ⟨by omega, Or.inr ⟨k, by omega, ⟨(x - k) / 2, by omega⟩⟩⟩⟩, ?_⟩
            unfold dTetraZ; dsimp only; rw [hm_y, hm_ym]; unfold hCost
            rw [abs_of_pos (show 0 < y by omega), abs_of_nonneg (show 0 ≤ y - 1 by omega)]
            rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rw [hx] <;> split_ifs <;> omega
          · by_cases hx_ge : 0 ≤ x
            · refine ⟨(x - 1, y), Or.inl ⟨rfl, Or.inl (by omega)⟩, ?_⟩
              unfold dTetraZ; dsimp only; rw [hm_y]; unfold hCost
              rw [abs_of_nonneg hx_ge]
              rcases abs_cases (x - 1) with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rw [hx] <;> split_ifs <;> omega
            · refine ⟨(x + 1, y), Or.inl ⟨rfl, Or.inr (by omega)⟩, ?_⟩
              unfold dTetraZ; dsimp only; rw [hm_y]; unfold hCost
              rw [abs_of_neg (show x < 0 by omega), abs_of_nonpos (show x + 1 ≤ 0 by omega)]
              split_ifs <;> omega
    · -- y < 0
      by_cases hyodd : y % 2 ≠ 0
      · refine ⟨(x, y + 1), Or.inr ⟨rfl, Or.inr ⟨by omega, Or.inl ⟨(y - 1) / 2, by omega⟩⟩⟩, ?_⟩
        have hm : mTetra (y + 1) = mTetra y := by unfold mTetra; omega
        unfold dTetraZ; dsimp only; rw [hm]
        rw [abs_of_neg (show y < 0 by omega), abs_of_nonpos (show y + 1 ≤ 0 by omega)]
        omega
      · -- y = 2k, k ≤ -1, mTetra y = -k, mTetra (y + 1) = -k - 1
        set k := y / 2
        have hm_y : mTetra y = -k := by unfold mTetra; omega
        have hm_yp : mTetra (y + 1) = -k - 1 := by unfold mTetra; omega
        by_cases hpar : (x - k) % 2 = 0
        · refine ⟨(x, y + 1), Or.inr ⟨rfl, Or.inr ⟨by omega, Or.inr ⟨k, by omega, ⟨(x - k) / 2, by omega⟩⟩⟩⟩, ?_⟩
          unfold dTetraZ; dsimp only; rw [hm_y, hm_yp]; unfold hCost
          rw [abs_of_neg (show y < 0 by omega), abs_of_neg (show y + 1 < 0 by omega)]
          rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rw [hx] <;> split_ifs <;> omega
        · by_cases hx_ge : 0 ≤ x
          · refine ⟨(x - 1, y), Or.inl ⟨rfl, Or.inl (by omega)⟩, ?_⟩
            unfold dTetraZ; dsimp only; rw [hm_y]; unfold hCost
            rw [abs_of_nonneg hx_ge]
            rcases abs_cases (x - 1) with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rw [hx] <;> split_ifs <;> omega
          · refine ⟨(x + 1, y), Or.inl ⟨rfl, Or.inr (by omega)⟩, ?_⟩
            unfold dTetraZ; dsimp only; rw [hm_y]; unfold hCost
            rw [abs_of_neg (show x < 0 by omega), abs_of_nonpos (show x + 1 ≤ 0 by omega)]
            split_ifs <;> omega

lemma exists_walk_eq_dTetra (v : ℤ × ℤ) :
    ∃ p : beyGraph.Walk (0, 0) v, p.length = dTetra v := by
  have h : ∀ n : ℕ, ∀ v : ℤ × ℤ, dTetra v = n → ∃ p : beyGraph.Walk (0, 0) v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      have hv0 : dTetraZ v = 0 := by have := dTetra_coe v; omega
      rw [dTetraZ_eq_zero_iff] at hv0
      subst hv0
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ n ih =>
      intro v hv
      have hne : v ≠ (0, 0) := by
        intro heq; subst heq
        have : dTetraZ (0, 0) = 0 := dTetraZ_root
        have := dTetra_coe (0, 0); omega
      obtain ⟨u, huv, hdu⟩ := exists_prev_neighbor v hne
      have hdu' : dTetra u = n := by
        have h1 := dTetra_coe u; have h2 := dTetra_coe v; omega
      obtain ⟨p, hp⟩ := ih u hdu'
      exact ⟨p.concat huv, by simp [hp]⟩
  exact h (dTetra v) v rfl

lemma edist_eq_dTetra (v : ℤ × ℤ) : beyGraph.edist (0, 0) v = (dTetra v : ℕ∞) := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_eq_dTetra v
    calc beyGraph.edist (0, 0) v ≤ p.length := SimpleGraph.edist_le p
      _ = (dTetra v : ℕ∞) := by rw [hp]
  · unfold SimpleGraph.edist
    apply le_iInf
    intro p
    have h := dTetra_le_walk_length p
    rw [dTetraZ_root, zero_add] at h
    have hc := dTetra_coe v
    exact_mod_cast (show (dTetra v : ℤ) ≤ p.length by omega)

/-! ### Step 2: Count points in the ball `{ v | dTetra v ≤ n }` -/

def rowCount (m R : ℤ) : ℕ :=
  if R < m then 0
  else if R = m then (m + 1).toNat
  else (2 * R + 1).toNat

lemma card_row_slice (m R : ℤ) (hm : 0 ≤ m) :
    ((Finset.Icc (-R - 1) (R + 1)).filter (fun dx : ℤ => hCost dx m ≤ R)).card = rowCount m R := by
  unfold rowCount
  split_ifs with hlt heq
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro dx _
    unfold hCost
    rcases abs_cases dx with ⟨habs, _⟩ | ⟨habs, _⟩ <;> rw [habs] <;> split_ifs <;> omega
  · rw [heq]
    have hset : (Finset.Icc (-m - 1) (m + 1)).filter (fun dx : ℤ => hCost dx m ≤ m) =
        (Finset.range (m + 1).toNat).image (fun k : ℕ => m - 2 * (k : ℤ)) := by
      ext dx
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨_, h⟩
        unfold hCost at h
        have h1 : -m ≤ dx ∧ dx ≤ m ∧ (m - dx) % 2 = 0 := by
          rcases abs_cases dx with ⟨habs, _⟩ | ⟨habs, _⟩ <;> rw [habs] at h <;> split_ifs at h <;> omega
        refine ⟨((m - dx) / 2).toNat, ?_, ?_⟩ <;> omega
      · rintro ⟨k, hk, rfl⟩
        refine ⟨by omega, ?_⟩
        unfold hCost
        rcases abs_cases (m - 2 * (k : ℤ)) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> rw [habs] <;> split_ifs <;> omega
    rw [hset, Finset.card_image_of_injective]
    · simp
    · intro a b hab; dsimp only at hab; omega
  · have hset : (Finset.Icc (-R - 1) (R + 1)).filter (fun dx : ℤ => hCost dx m ≤ R) =
        Finset.Icc (-R) R := by
      ext dx
      simp only [Finset.mem_filter, Finset.mem_Icc]
      unfold hCost
      constructor
      · rintro ⟨_, h⟩
        rcases abs_cases dx with ⟨habs, _⟩ | ⟨habs, _⟩ <;> rw [habs] at h <;> split_ifs at h <;> omega
      · intro h
        refine ⟨by omega, ?_⟩
        rcases abs_cases dx with ⟨habs, _⟩ | ⟨habs, _⟩ <;> rw [habs] <;> split_ifs <;> omega
    rw [hset, Int.card_Icc]
    congr 1; omega

lemma a_eq_sum_rowCount (n : ℕ) :
    a n = ∑ y ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (rowCount (mTetra y) ((n : ℤ) - |y|) : ℤ) := by
  have hball_fin : ∀ N : ℕ, ({ v : ℤ × ℤ | dTetra v ≤ N }).Finite := by
    intro N
    apply Set.Finite.subset ((Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) + 1) ×ˢ Finset.Icc (-(N : ℤ)) (N : ℤ)).finite_toSet)
    intro ⟨x, y⟩ hv
    simp only [Set.mem_setOf_eq] at hv
    have hc := dTetra_coe (x, y)
    have hle : dTetraZ (x, y) ≤ N := by omega
    unfold dTetraZ hCost at hle
    simp only at hle
    have hm := mTetra_nonneg y
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
    rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases y with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rw [h1, h2] at hle <;> split_ifs at hle <;> omega
  have ha_ncard : a n = (Set.ncard { v : ℤ × ℤ | dTetra v ≤ n } : ℤ) := by
    unfold a shell
    have heq_sets : ∀ k, { v : ℤ × ℤ | beyGraph.edist (0, 0) v = (k : ℕ∞) } =
        { v : ℤ × ℤ | dTetra v = k } := by
      intro k; ext v; simp [edist_eq_dTetra]
    simp_rw [heq_sets]
    suffices h : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), Set.ncard { v : ℤ × ℤ | dTetra v = k } =
        Set.ncard { v : ℤ × ℤ | dTetra v ≤ N } by
      exact_mod_cast h n
    intro N
    induction N with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton]
      congr 1; ext v; simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have hunion : { v : ℤ × ℤ | dTetra v ≤ N + 1 } =
          { v : ℤ × ℤ | dTetra v ≤ N } ∪ { v : ℤ × ℤ | dTetra v = N + 1 } := by
        ext v; simp only [Set.mem_setOf_eq, Set.mem_union]; omega
      have hdisj : Disjoint { v : ℤ × ℤ | dTetra v ≤ N } { v : ℤ × ℤ | dTetra v = N + 1 } := by
        rw [Set.disjoint_left]; intro v h1 h2; simp only [Set.mem_setOf_eq] at h1 h2; omega
      have hfin2 : ({ v : ℤ × ℤ | dTetra v = N + 1 }).Finite :=
        (hball_fin (N + 1)).subset (fun v hv => by simp only [Set.mem_setOf_eq] at hv ⊢; omega)
      rw [hunion, Set.ncard_union_eq hdisj (hball_fin N) hfin2]
  rw [ha_ncard]
  let g : (Σ _ : ℤ, ℤ) ↪ ℤ × ℤ :=
    ⟨fun p => (p.2, p.1), fun ⟨y1, x1⟩ ⟨y2, x2⟩ h => by simp at h; exact Sigma.ext h.2 (heq_of_eq h.1)⟩
  have hg : ∀ p : Σ _ : ℤ, ℤ, g p = (p.2, p.1) := fun _ => rfl
  let box : Finset (ℤ × ℤ) :=
    (Finset.Icc (-(n : ℤ)) (n : ℤ)).sigma (fun y =>
      (Finset.Icc (-((n : ℤ) - |y|) - 1) (((n : ℤ) - |y|) + 1)).filter
        (fun dx : ℤ => hCost dx (mTetra y) ≤ (n : ℤ) - |y|)) |>.map g
  have hset_eq : { v : ℤ × ℤ | dTetra v ≤ n } = (box : Set (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_setOf_eq, Finset.mem_coe, box, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_Icc, Finset.mem_filter, hg, Prod.mk.injEq]
    constructor
    · intro hv
      have hc := dTetra_coe (x, y)
      have hle : dTetraZ (x, y) ≤ n := by omega
      unfold dTetraZ at hle
      simp only at hle
      have hm := mTetra_nonneg y
      have hh := hCost_nonneg x (mTetra y) hm
      have hyb : -(n : ℤ) ≤ y ∧ y ≤ (n : ℤ) := by
        rcases abs_cases y with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2] at hle <;> omega
      refine ⟨⟨y, x⟩, ⟨hyb, ⟨⟨?_, ?_⟩, by dsimp only; omega⟩⟩, rfl, rfl⟩
      · dsimp only
        unfold hCost at hle
        rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at hle <;> split_ifs at hle <;> omega
      · dsimp only
        unfold hCost at hle
        rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] at hle <;> split_ifs at hle <;> omega
    · rintro ⟨⟨y', x'⟩, ⟨⟨hy1, hy2⟩, ⟨_, hcost⟩⟩, rfl, rfl⟩
      dsimp only at hy1 hy2 hcost ⊢
      have hc := dTetra_coe (x', y')
      have hle : dTetraZ (x', y') ≤ n := by unfold dTetraZ; simp only; omega
      omega
  rw [hset_eq, Set.ncard_coe_finset]
  dsimp only [box]
  rw [Finset.card_map, Finset.card_sigma]
  push_cast
  apply Finset.sum_congr rfl
  intro y _
  rw [card_row_slice (mTetra y) ((n : ℤ) - |y|) (mTetra_nonneg y)]

/-! ### Step 3: Explicit quadratic formula in `q` for `n = 3*q + r` -/

lemma sum_pos_quad (n : ℕ) :
    (∑ y ∈ Finset.Icc (1 : ℤ) (n : ℤ), (rowCount (mTetra y) ((n : ℤ) - |y|) : ℤ)) =
      let q : ℤ := (n / 3 : ℕ)
      if n % 3 = 0 then 8 * q ^ 2
      else if n % 3 = 1 then 8 * q ^ 2 + 5 * q + 1
      else 8 * q ^ 2 + 11 * q + 4 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 6 with hn | hn
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hm3 : 3 ≤ m := by omega
      have ihm := ih m (by omega)
      let f : ℤ ↪ ℤ := ⟨fun y => y + 2, fun a b h => by dsimp only at h; omega⟩
      have hf : ∀ y, f y = y + 2 := fun _ => rfl
      have hsplit : Finset.Icc (1 : ℤ) ((m + 3 : ℕ) : ℤ) =
          ({1, 2} : Finset ℤ) ∪ (Finset.Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ)).map f := by
        ext y; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_map, hf]
        constructor
        · intro hy
          by_cases h1 : y = 1
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : y = 2
            · exact Or.inl (Or.inr h2)
            · exact Or.inr ⟨y - 2, by omega, by omega⟩
        · rintro ((rfl | rfl) | ⟨y', hy', rfl⟩) <;> omega
      have hdisj : Disjoint ({1, 2} : Finset ℤ)
          ((Finset.Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ)).map f) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
        simp only [Finset.mem_map, Finset.mem_Icc, hf] at hy2
        rcases hy2 with ⟨y', hy', rfl⟩
        omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_map]
      simp_rw [hf]
      have hsplit2 : Finset.Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ) =
          Finset.Icc (1 : ℤ) (m : ℤ) ∪ {((m + 1 : ℕ) : ℤ)} := by
        ext y; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      have hdisj2 : Disjoint (Finset.Icc (1 : ℤ) (m : ℤ)) {((m + 1 : ℕ) : ℤ)} := by
        rw [Finset.disjoint_right]; intro y hy; simp at hy ⊢; omega
      rw [hsplit2, Finset.sum_union hdisj2, Finset.sum_singleton]
      have hlast0 : (rowCount (mTetra (((m + 1 : ℕ) : ℤ) + 2))
          (((m + 3 : ℕ) : ℤ) - |((m + 1 : ℕ) : ℤ) + 2|) : ℤ) = 0 := by
        have hab : |((m + 1 : ℕ) : ℤ) + 2| = ((m + 1 : ℕ) : ℤ) + 2 := abs_of_nonneg (by omega)
        rw [hab]
        unfold rowCount mTetra; split_ifs <;> omega
      rw [hlast0, add_zero]
      have hdiff : ∀ y ∈ Finset.Icc (1 : ℤ) (m : ℤ),
          (rowCount (mTetra (y + 2)) (((m + 3 : ℕ) : ℤ) - |y + 2|) : ℤ) =
            (rowCount (mTetra y) ((m : ℤ) - |y|) : ℤ) +
            if (m : ℤ) - y < mTetra y then 0
            else if (m : ℤ) - y = mTetra y then 1 else 2 := by
        intro y hy
        simp only [Finset.mem_Icc] at hy
        have hmy : mTetra (y + 2) = mTetra y + 1 := by unfold mTetra; omega
        have hab1 : |y + 2| = y + 2 := abs_of_nonneg (by omega)
        have hab2 : |y| = y := abs_of_nonneg (by omega)
        rw [hmy, hab1, hab2]
        unfold rowCount
        have hmt := mTetra_nonneg y
        split_ifs <;> omega
      rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, ihm]
      set q : ℕ := m / 3
      have hq1 : 1 ≤ q := by omega
      have hlt_iff : ∀ y : ℤ, 1 ≤ y → ((m : ℤ) - y < mTetra y ↔
          if m % 3 = 0 then 2 * (q : ℤ) < y
          else if m % 3 = 1 then 2 * (q : ℤ) + 1 < y
          else 2 * (q : ℤ) + 2 < y) := by
        intro y hy; unfold mTetra; split_ifs <;> omega
      have heq_iff : ∀ y : ℤ, 1 ≤ y → ((m : ℤ) - y = mTetra y ↔
          if m % 3 = 0 then False
          else if m % 3 = 1 then y = 2 * (q : ℤ) + 1
          else y = 2 * (q : ℤ) + 2) := by
        intro y hy; unfold mTetra; split_ifs <;> constructor <;> intro h <;> (try cases h) <;> omega
      have hinc : (∑ y ∈ Finset.Icc (1 : ℤ) (m : ℤ),
          (if (m : ℤ) - y < mTetra y then (0 : ℤ)
           else if (m : ℤ) - y = mTetra y then 1 else 2)) =
          if m % 3 = 0 then 4 * (q : ℤ)
          else if m % 3 = 1 then 4 * (q : ℤ) + 1
          else 4 * (q : ℤ) + 3 := by
        by_cases hr0 : m % 3 = 0
        · simp only [hr0, ite_true]
          have hsub1 : Finset.Icc (1 : ℤ) (m : ℤ) =
              Finset.Icc (1 : ℤ) (2 * (q : ℤ)) ∪ Finset.Icc (2 * (q : ℤ) + 1) (m : ℤ) := by
            ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          rw [hsub1, Finset.sum_union]
          · have hs1 : ∑ y ∈ Finset.Icc (1 : ℤ) (2 * (q : ℤ)),
                (if (m : ℤ) - y < mTetra y then (0 : ℤ)
                 else if (m : ℤ) - y = mTetra y then 1 else 2) =
                ∑ _y ∈ Finset.Icc (1 : ℤ) (2 * (q : ℤ)), (2 : ℤ) := by
              apply Finset.sum_congr rfl; intro y hy
              simp only [Finset.mem_Icc] at hy
              rw [if_neg (by rw [hlt_iff y hy.1, if_pos hr0]; omega),
                  if_neg (by rw [heq_iff y hy.1, if_pos hr0]; tauto)]
            have hs2 : ∑ y ∈ Finset.Icc (2 * (q : ℤ) + 1) (m : ℤ),
                (if (m : ℤ) - y < mTetra y then (0 : ℤ)
                 else if (m : ℤ) - y = mTetra y then 1 else 2) = 0 := by
              apply Finset.sum_eq_zero; intro y hy
              simp only [Finset.mem_Icc] at hy
              rw [if_pos (by rw [hlt_iff y (by omega), if_pos hr0]; omega)]
            rw [hs1, hs2, add_zero, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
            omega
          · rw [Finset.disjoint_left]; intro y hy1 hy2; simp at hy1 hy2; omega
        · by_cases hr1 : m % 3 = 1
          · simp only [hr0, hr1, ite_false, ite_true]
            have hsub1 : Finset.Icc (1 : ℤ) (m : ℤ) =
                (Finset.Icc (1 : ℤ) (2 * (q : ℤ)) ∪ {2 * (q : ℤ) + 1}) ∪
                  Finset.Icc (2 * (q : ℤ) + 2) (m : ℤ) := by
              ext y; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
            rw [hsub1, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
            · have hs1 : ∑ y ∈ Finset.Icc (1 : ℤ) (2 * (q : ℤ)),
                  (if (m : ℤ) - y < mTetra y then (0 : ℤ)
                   else if (m : ℤ) - y = mTetra y then 1 else 2) =
                  ∑ _y ∈ Finset.Icc (1 : ℤ) (2 * (q : ℤ)), (2 : ℤ) := by
                apply Finset.sum_congr rfl; intro y hy
                simp only [Finset.mem_Icc] at hy
                rw [if_neg (by rw [hlt_iff y hy.1, if_neg hr0, if_pos hr1]; omega),
                    if_neg (by rw [heq_iff y hy.1, if_neg hr0, if_pos hr1]; omega)]
              have hs2 : (if (m : ℤ) - (2 * (q : ℤ) + 1) < mTetra (2 * (q : ℤ) + 1) then (0 : ℤ)
                  else if (m : ℤ) - (2 * (q : ℤ) + 1) = mTetra (2 * (q : ℤ) + 1) then 1 else 2) = 1 := by
                rw [if_neg (by rw [hlt_iff (2 * (q : ℤ) + 1) (by omega), if_neg hr0, if_pos hr1]; omega),
                    if_pos (by rw [heq_iff (2 * (q : ℤ) + 1) (by omega), if_neg hr0, if_pos hr1])]
              have hs3 : ∑ y ∈ Finset.Icc (2 * (q : ℤ) + 2) (m : ℤ),
                  (if (m : ℤ) - y < mTetra y then (0 : ℤ)
                   else if (m : ℤ) - y = mTetra y then 1 else 2) = 0 := by
                apply Finset.sum_eq_zero; intro y hy
                simp only [Finset.mem_Icc] at hy
                rw [if_pos (by rw [hlt_iff y (by omega), if_neg hr0, if_pos hr1]; omega)]
              rw [hs1, hs2, hs3, add_zero, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
              omega
            · rw [Finset.disjoint_right]; intro y hy; simp at hy ⊢; omega
            · rw [Finset.disjoint_left]; intro y hy1 hy2; simp at hy1 hy2; omega
          · simp only [hr0, hr1, ite_false]
            have hsub1 : Finset.Icc (1 : ℤ) (m : ℤ) =
                (Finset.Icc (1 : ℤ) (2 * (q : ℤ) + 1) ∪ {2 * (q : ℤ) + 2}) ∪
                  Finset.Icc (2 * (q : ℤ) + 3) (m : ℤ) := by
              ext y; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
            rw [hsub1, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
            · have hs1 : ∑ y ∈ Finset.Icc (1 : ℤ) (2 * (q : ℤ) + 1),
                  (if (m : ℤ) - y < mTetra y then (0 : ℤ)
                   else if (m : ℤ) - y = mTetra y then 1 else 2) =
                  ∑ _y ∈ Finset.Icc (1 : ℤ) (2 * (q : ℤ) + 1), (2 : ℤ) := by
                apply Finset.sum_congr rfl; intro y hy
                simp only [Finset.mem_Icc] at hy
                rw [if_neg (by rw [hlt_iff y hy.1, if_neg hr0, if_neg hr1]; omega),
                    if_neg (by rw [heq_iff y hy.1, if_neg hr0, if_neg hr1]; omega)]
              have hs2 : (if (m : ℤ) - (2 * (q : ℤ) + 2) < mTetra (2 * (q : ℤ) + 2) then (0 : ℤ)
                  else if (m : ℤ) - (2 * (q : ℤ) + 2) = mTetra (2 * (q : ℤ) + 2) then 1 else 2) = 1 := by
                rw [if_neg (by rw [hlt_iff (2 * (q : ℤ) + 2) (by omega), if_neg hr0, if_neg hr1]; omega),
                    if_pos (by rw [heq_iff (2 * (q : ℤ) + 2) (by omega), if_neg hr0, if_neg hr1])]
              have hs3 : ∑ y ∈ Finset.Icc (2 * (q : ℤ) + 3) (m : ℤ),
                  (if (m : ℤ) - y < mTetra y then (0 : ℤ)
                   else if (m : ℤ) - y = mTetra y then 1 else 2) = 0 := by
                apply Finset.sum_eq_zero; intro y hy
                simp only [Finset.mem_Icc] at hy
                rw [if_pos (by rw [hlt_iff y (by omega), if_neg hr0, if_neg hr1]; omega)]
              rw [hs1, hs2, hs3, add_zero, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
              omega
            · rw [Finset.disjoint_right]; intro y hy; simp at hy ⊢; omega
            · rw [Finset.disjoint_left]; intro y hy1 hy2; simp at hy1 hy2; omega
      rw [hinc]
      have h12 : ∑ y ∈ ({1, 2} : Finset ℤ), (rowCount (mTetra y) (((m + 3 : ℕ) : ℤ) - |y|) : ℤ) =
          4 * (m : ℤ) + 8 := by
        rw [Finset.sum_pair (by decide : (1 : ℤ) ≠ 2)]
        have ha1 : |(1 : ℤ)| = 1 := by norm_num
        have ha2 : |(2 : ℤ)| = 2 := by norm_num
        rw [ha1, ha2]
        unfold rowCount mTetra
        split_ifs <;> omega
      rw [h12]
      have hdiv : ((m + 3) / 3 : ℕ) = q + 1 := by omega
      have hmod : (m + 3) % 3 = m % 3 := by omega
      dsimp only
      rw [hdiv, hmod]
      push_cast
      have hmod3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hmod3 with hm | hm | hm
      · have hmeq : (m : ℤ) = 3 * (q : ℤ) := by omega
        simp only [hm, ite_true, ite_false]
        rw [hmeq]; ring
      · have hmeq : (m : ℤ) = 3 * (q : ℤ) + 1 := by omega
        simp only [hm, ite_true, ite_false, show (1 : ℕ) ≠ 0 by omega]
        rw [hmeq]; ring
      · have hmeq : (m : ℤ) = 3 * (q : ℤ) + 2 := by omega
        simp only [hm, ite_true, ite_false, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
        rw [hmeq]; ring

set_option maxHeartbeats 800000 in
lemma sum_neg_quad (n : ℕ) :
    (∑ y ∈ Finset.Icc (-(n : ℤ)) (-1 : ℤ), (rowCount (mTetra y) ((n : ℤ) - |y|) : ℤ)) =
      let q : ℤ := (n / 3 : ℕ)
      if n % 3 = 0 then 8 * q ^ 2 - q
      else if n % 3 = 1 then 8 * q ^ 2 + 5 * q + 1
      else 8 * q ^ 2 + 10 * q + 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 6 with hn | hn
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hm3 : 3 ≤ m := by omega
      have ihm := ih m (by omega)
      let f : ℤ ↪ ℤ := ⟨fun y => y - 2, fun a b h => by dsimp only at h; omega⟩
      have hf : ∀ y, f y = y - 2 := fun _ => rfl
      have hsplit : Finset.Icc (-((m + 3 : ℕ) : ℤ)) (-1 : ℤ) =
          ({-1, -2} : Finset ℤ) ∪ (Finset.Icc (-((m + 1 : ℕ) : ℤ)) (-1 : ℤ)).map f := by
        ext y; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_map, hf]
        constructor
        · intro hy
          by_cases h1 : y = -1
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : y = -2
            · exact Or.inl (Or.inr h2)
            · exact Or.inr ⟨y + 2, by omega, by omega⟩
        · rintro ((rfl | rfl) | ⟨y', hy', rfl⟩) <;> omega
      have hdisj : Disjoint ({-1, -2} : Finset ℤ)
          ((Finset.Icc (-((m + 1 : ℕ) : ℤ)) (-1 : ℤ)).map f) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
        simp only [Finset.mem_map, Finset.mem_Icc, hf] at hy2
        rcases hy2 with ⟨y', hy', rfl⟩
        omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_map]
      simp_rw [hf]
      have hsplit2 : Finset.Icc (-((m + 1 : ℕ) : ℤ)) (-1 : ℤ) =
          Finset.Icc (-(m : ℤ)) (-1 : ℤ) ∪ {-((m + 1 : ℕ) : ℤ)} := by
        ext y; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      have hdisj2 : Disjoint (Finset.Icc (-(m : ℤ)) (-1 : ℤ)) {-((m + 1 : ℕ) : ℤ)} := by
        rw [Finset.disjoint_right]; intro y hy; simp at hy ⊢; omega
      rw [hsplit2, Finset.sum_union hdisj2, Finset.sum_singleton]
      have hlast0 : (rowCount (mTetra (-((m + 1 : ℕ) : ℤ) - 2))
          (((m + 3 : ℕ) : ℤ) - |-((m + 1 : ℕ) : ℤ) - 2|) : ℤ) = 0 := by
        have hab : |-((m + 1 : ℕ) : ℤ) - 2| = ((m + 1 : ℕ) : ℤ) + 2 := by
          rw [abs_of_neg (by omega)]; ring
        rw [hab]
        unfold rowCount mTetra; split_ifs <;> omega
      rw [hlast0, add_zero]
      have hdiff : ∀ y ∈ Finset.Icc (-(m : ℤ)) (-1 : ℤ),
          (rowCount (mTetra (y - 2)) (((m + 3 : ℕ) : ℤ) - |y - 2|) : ℤ) =
            (rowCount (mTetra y) ((m : ℤ) - |y|) : ℤ) +
            if (m : ℤ) + y < mTetra y then 0
            else if (m : ℤ) + y = mTetra y then 1 else 2 := by
        intro y hy
        simp only [Finset.mem_Icc] at hy
        have hmy : mTetra (y - 2) = mTetra y + 1 := by unfold mTetra; omega
        have hab1 : |y - 2| = -(y - 2) := abs_of_nonpos (by omega)
        have hab2 : |y| = -y := abs_of_nonpos (by omega)
        rw [hmy, hab1, hab2]
        unfold rowCount
        have hmt := mTetra_nonneg y
        split_ifs <;> omega
      rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, ihm]
      have hreidx : (∑ y ∈ Finset.Icc (-(m : ℤ)) (-1 : ℤ),
          (if (m : ℤ) + y < mTetra y then (0 : ℤ)
           else if (m : ℤ) + y = mTetra y then 1 else 2)) =
          ∑ z ∈ Finset.Icc (1 : ℤ) (m : ℤ),
            (if (m : ℤ) - z < mTetra (-z) then (0 : ℤ)
             else if (m : ℤ) - z = mTetra (-z) then 1 else 2) := by
        refine Finset.sum_bij (fun y _ => -y) ?_ ?_ ?_ ?_
        · intro y hy; simp only [Finset.mem_Icc] at hy ⊢; omega
        · intro y1 _ y2 _ h; omega
        · intro z hz; refine ⟨-z, ?_, by ring⟩; simp only [Finset.mem_Icc] at hz ⊢; omega
        · intro y _; simp [sub_neg_eq_add]
      rw [hreidx]
      set q : ℕ := m / 3
      have hq1 : 1 ≤ q := by omega
      have hlt_iff : ∀ z : ℤ, 1 ≤ z → ((m : ℤ) - z < mTetra (-z) ↔
          if m % 3 = 0 then 2 * (q : ℤ) < z
          else if m % 3 = 1 then 2 * (q : ℤ) + 1 < z
          else 2 * (q : ℤ) + 1 < z) := by
        intro z hz; unfold mTetra; split_ifs <;> omega
      have heq_iff : ∀ z : ℤ, 1 ≤ z → ((m : ℤ) - z = mTetra (-z) ↔
          if m % 3 = 0 then z = 2 * (q : ℤ)
          else if m % 3 = 1 then z = 2 * (q : ℤ) + 1
          else False) := by
        intro z hz; unfold mTetra; split_ifs <;> constructor <;> intro h <;> (try cases h) <;> omega
      have hinc : (∑ z ∈ Finset.Icc (1 : ℤ) (m : ℤ),
          (if (m : ℤ) - z < mTetra (-z) then (0 : ℤ)
           else if (m : ℤ) - z = mTetra (-z) then 1 else 2)) =
          if m % 3 = 0 then 4 * (q : ℤ) - 1
          else if m % 3 = 1 then 4 * (q : ℤ) + 1
          else 4 * (q : ℤ) + 2 := by
        by_cases hr0 : m % 3 = 0
        · simp only [hr0, ite_true]
          have hsub1 : Finset.Icc (1 : ℤ) (m : ℤ) =
              (Finset.Icc (1 : ℤ) (2 * (q : ℤ) - 1) ∪ {2 * (q : ℤ)}) ∪
                Finset.Icc (2 * (q : ℤ) + 1) (m : ℤ) := by
            ext z; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
          rw [hsub1, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
          · have hs1 : ∑ z ∈ Finset.Icc (1 : ℤ) (2 * (q : ℤ) - 1),
                (if (m : ℤ) - z < mTetra (-z) then (0 : ℤ)
                 else if (m : ℤ) - z = mTetra (-z) then 1 else 2) =
                ∑ _z ∈ Finset.Icc (1 : ℤ) (2 * (q : ℤ) - 1), (2 : ℤ) := by
              apply Finset.sum_congr rfl; intro z hz
              simp only [Finset.mem_Icc] at hz
              rw [if_neg (by rw [hlt_iff z hz.1, if_pos hr0]; omega),
                  if_neg (by rw [heq_iff z hz.1, if_pos hr0]; omega)]
            have hs2 : (if (m : ℤ) - 2 * (q : ℤ) < mTetra (-(2 * (q : ℤ))) then (0 : ℤ)
                else if (m : ℤ) - 2 * (q : ℤ) = mTetra (-(2 * (q : ℤ))) then 1 else 2) = 1 := by
              rw [if_neg (by rw [hlt_iff (2 * (q : ℤ)) (by omega), if_pos hr0]; omega),
                  if_pos (by rw [heq_iff (2 * (q : ℤ)) (by omega), if_pos hr0])]
            have hs3 : ∑ z ∈ Finset.Icc (2 * (q : ℤ) + 1) (m : ℤ),
                (if (m : ℤ) - z < mTetra (-z) then (0 : ℤ)
                 else if (m : ℤ) - z = mTetra (-z) then 1 else 2) = 0 := by
              apply Finset.sum_eq_zero; intro z hz
              simp only [Finset.mem_Icc] at hz
              rw [if_pos (by rw [hlt_iff z (by omega), if_pos hr0]; omega)]
            rw [hs1, hs2, hs3, add_zero, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
            omega
          · rw [Finset.disjoint_right]; intro z hz; simp at hz ⊢; omega
          · rw [Finset.disjoint_left]; intro z hz1 hz2; simp at hz1 hz2; omega
        · by_cases hr1 : m % 3 = 1
          · simp only [hr0, hr1, ite_false, ite_true]
            have hsub1 : Finset.Icc (1 : ℤ) (m : ℤ) =
                (Finset.Icc (1 : ℤ) (2 * (q : ℤ)) ∪ {2 * (q : ℤ) + 1}) ∪
                  Finset.Icc (2 * (q : ℤ) + 2) (m : ℤ) := by
              ext z; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
            rw [hsub1, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
            · have hs1 : ∑ z ∈ Finset.Icc (1 : ℤ) (2 * (q : ℤ)),
                  (if (m : ℤ) - z < mTetra (-z) then (0 : ℤ)
                   else if (m : ℤ) - z = mTetra (-z) then 1 else 2) =
                  ∑ _z ∈ Finset.Icc (1 : ℤ) (2 * (q : ℤ)), (2 : ℤ) := by
                apply Finset.sum_congr rfl; intro z hz
                simp only [Finset.mem_Icc] at hz
                rw [if_neg (by rw [hlt_iff z hz.1, if_neg hr0, if_pos hr1]; omega),
                    if_neg (by rw [heq_iff z hz.1, if_neg hr0, if_pos hr1]; omega)]
              have hs2 : (if (m : ℤ) - (2 * (q : ℤ) + 1) < mTetra (-(2 * (q : ℤ) + 1)) then (0 : ℤ)
                  else if (m : ℤ) - (2 * (q : ℤ) + 1) = mTetra (-(2 * (q : ℤ) + 1)) then 1 else 2) = 1 := by
                rw [if_neg (by rw [hlt_iff (2 * (q : ℤ) + 1) (by omega), if_neg hr0, if_pos hr1]; omega),
                    if_pos (by rw [heq_iff (2 * (q : ℤ) + 1) (by omega), if_neg hr0, if_pos hr1])]
              have hs3 : ∑ z ∈ Finset.Icc (2 * (q : ℤ) + 2) (m : ℤ),
                  (if (m : ℤ) - z < mTetra (-z) then (0 : ℤ)
                   else if (m : ℤ) - z = mTetra (-z) then 1 else 2) = 0 := by
                apply Finset.sum_eq_zero; intro z hz
                simp only [Finset.mem_Icc] at hz
                rw [if_pos (by rw [hlt_iff z (by omega), if_neg hr0, if_pos hr1]; omega)]
              rw [hs1, hs2, hs3, add_zero, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
              omega
            · rw [Finset.disjoint_right]; intro z hz; simp at hz ⊢; omega
            · rw [Finset.disjoint_left]; intro z hz1 hz2; simp at hz1 hz2; omega
          · simp only [hr0, hr1, ite_false]
            have hsub1 : Finset.Icc (1 : ℤ) (m : ℤ) =
                Finset.Icc (1 : ℤ) (2 * (q : ℤ) + 1) ∪ Finset.Icc (2 * (q : ℤ) + 2) (m : ℤ) := by
              ext z; simp only [Finset.mem_Icc, Finset.mem_union]; omega
            rw [hsub1, Finset.sum_union]
            · have hs1 : ∑ z ∈ Finset.Icc (1 : ℤ) (2 * (q : ℤ) + 1),
                  (if (m : ℤ) - z < mTetra (-z) then (0 : ℤ)
                   else if (m : ℤ) - z = mTetra (-z) then 1 else 2) =
                  ∑ _z ∈ Finset.Icc (1 : ℤ) (2 * (q : ℤ) + 1), (2 : ℤ) := by
                apply Finset.sum_congr rfl; intro z hz
                simp only [Finset.mem_Icc] at hz
                rw [if_neg (by rw [hlt_iff z hz.1, if_neg hr0, if_neg hr1]; omega),
                    if_neg (by rw [heq_iff z hz.1, if_neg hr0, if_neg hr1]; tauto)]
              have hs2 : ∑ z ∈ Finset.Icc (2 * (q : ℤ) + 2) (m : ℤ),
                  (if (m : ℤ) - z < mTetra (-z) then (0 : ℤ)
                   else if (m : ℤ) - z = mTetra (-z) then 1 else 2) = 0 := by
                apply Finset.sum_eq_zero; intro z hz
                simp only [Finset.mem_Icc] at hz
                rw [if_pos (by rw [hlt_iff z (by omega), if_neg hr0, if_neg hr1]; omega)]
              rw [hs1, hs2, add_zero, Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
              omega
            · rw [Finset.disjoint_left]; intro z hz1 hz2; simp at hz1 hz2; omega
      rw [hinc]
      have h12 : ∑ y ∈ ({-1, -2} : Finset ℤ), (rowCount (mTetra y) (((m + 3 : ℕ) : ℤ) - |y|) : ℤ) =
          4 * (m : ℤ) + 8 := by
        rw [Finset.sum_pair (by decide : (-1 : ℤ) ≠ -2)]
        have ha1 : |(-1 : ℤ)| = 1 := by norm_num
        have ha2 : |(-2 : ℤ)| = 2 := by norm_num
        rw [ha1, ha2]
        unfold rowCount mTetra
        split_ifs <;> omega
      rw [h12]
      have hdiv : ((m + 3) / 3 : ℕ) = q + 1 := by omega
      have hmod : (m + 3) % 3 = m % 3 := by omega
      dsimp only
      rw [hdiv, hmod]
      push_cast
      have hmod3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hmod3 with hm | hm | hm
      · have hmeq : (m : ℤ) = 3 * (q : ℤ) := by omega
        simp only [hm, ite_true, ite_false]
        rw [hmeq]; ring
      · have hmeq : (m : ℤ) = 3 * (q : ℤ) + 1 := by omega
        simp only [hm, ite_true, ite_false, show (1 : ℕ) ≠ 0 by omega]
        rw [hmeq]; ring
      · have hmeq : (m : ℤ) = 3 * (q : ℤ) + 2 := by omega
        simp only [hm, ite_true, ite_false, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega]
        rw [hmeq]; ring

lemma a_closed (n : ℕ) :
    a n =
      let q : ℤ := (n / 3 : ℕ)
      if n % 3 = 0 then 16 * q ^ 2 + 5 * q + 1
      else if n % 3 = 1 then 16 * q ^ 2 + 16 * q + 5
      else 16 * q ^ 2 + 27 * q + 12 := by
  rw [a_eq_sum_rowCount]
  have hsplit : Finset.Icc (-(n : ℤ)) (n : ℤ) =
      (Finset.Icc (-(n : ℤ)) (-1 : ℤ) ∪ {0}) ∪ Finset.Icc (1 : ℤ) (n : ℤ) := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  rw [hsplit, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
  · rw [sum_neg_quad n, sum_pos_quad n]
    have h0 : (rowCount (mTetra 0) ((n : ℤ) - |(0 : ℤ)|) : ℤ) = 2 * (n : ℤ) + 1 := by
      simp only [abs_zero, sub_zero]
      unfold rowCount mTetra; split_ifs <;> omega
    rw [h0]
    set q : ℕ := n / 3
    have hn_eq : (n : ℤ) = 3 * (q : ℤ) + (n % 3 : ℕ) := by
      exact_mod_cast (Nat.div_add_mod n 3).symm
    dsimp only
    have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hmod with hm | hm | hm <;> simp only [hm, ite_true, ite_false, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, show (1 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega] at hn_eq ⊢ <;> linarith
  · rw [Finset.disjoint_right]; intro y hy; simp at hy ⊢; omega
  · rw [Finset.disjoint_left]; intro y hy1 hy2; simp at hy1 hy2; omega

/-! ### Control lemmas for the listed OEIS A298791 terms -/

lemma a_0 : a 0 = 1 := by rw [a_closed]; norm_num
lemma a_1 : a 1 = 5 := by rw [a_closed]; norm_num
lemma a_2 : a 2 = 12 := by rw [a_closed]; norm_num
lemma a_3 : a 3 = 22 := by rw [a_closed]; norm_num
lemma a_4 : a 4 = 37 := by rw [a_closed]; norm_num
lemma a_5 : a 5 = 55 := by rw [a_closed]; norm_num
lemma a_6 : a 6 = 75 := by rw [a_closed]; norm_num

lemma a_second_diff (n : ℕ) : a (n + 6) - 2 * a (n + 3) + a n = 32 := by
  rw [a_closed (n + 6), a_closed (n + 3), a_closed n]
  set q : ℕ := n / 3
  have hd6 : (n + 6) / 3 = q + 2 := by omega
  have hd3 : (n + 3) / 3 = q + 1 := by omega
  have hm6 : (n + 6) % 3 = n % 3 := by omega
  have hm3 : (n + 3) % 3 = n % 3 := by omega
  dsimp only
  rw [hd6, hd3, hm6, hm3]
  push_cast
  split_ifs <;> ring

lemma a_rec (n : ℕ) :
    a (n + 7) = a (n + 6) + 2 * a (n + 4) - 2 * a (n + 3) - a (n + 1) + a n := by
  have h1 := a_second_diff (n + 1)
  have h0 := a_second_diff n
  linarith

end P298791

theorem OMA.solution : type_of% @OMA.S_oeis_a298791.main := by
  refine ⟨P298791.a_rec, ?_⟩
  have hp : ((1 - X) ^ 3 * (1 + X + X ^ 2) ^ 2 : PowerSeries ℤ) =
      1 - X ^ 1 - C 2 * X ^ 3 + C 2 * X ^ 4 + X ^ 6 - X ^ 7 := by
    simp only [map_ofNat]
    ring
  have hq : ∀ F : PowerSeries ℤ,
      (1 - X ^ 1 - C 2 * X ^ 3 + C 2 * X ^ 4 + X ^ 6 - X ^ 7) * F =
        F - F * X ^ 1 - C 2 * (F * X ^ 3) + C 2 * (F * X ^ 4) + F * X ^ 6 - F * X ^ 7 :=
    fun F => by ring
  have hr : ((1 + X) ^ 4 * (1 + X ^ 2) : PowerSeries ℤ) =
      1 + C 4 * X ^ 1 + C 7 * X ^ 2 + C 8 * X ^ 3 + C 7 * X ^ 4 + C 4 * X ^ 5 + X ^ 6 := by
    simp only [map_ofNat]
    ring
  rw [hp, hq, hr]
  clear hp hq hr
  ext n
  simp only [map_sub, map_add, coeff_mul_X_pow', coeff_C_mul, coeff_mk, coeff_X_pow, coeff_one,
    coeff_C]
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;>
      simp [P298791.a_0, P298791.a_1, P298791.a_2, P298791.a_3, P298791.a_4, P298791.a_5,
        P298791.a_6]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have h := P298791.a_rec m
    simp (disch := omega) only [if_pos, if_neg]
    rw [show m + 7 - 1 = m + 6 by omega, show m + 7 - 3 = m + 4 by omega,
      show m + 7 - 4 = m + 3 by omega, show m + 7 - 6 = m + 1 by omega,
      show m + 7 - 7 = m by omega]
    linarith
