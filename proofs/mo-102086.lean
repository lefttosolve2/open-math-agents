import OMAStatements.S_mo_102086
import Mathlib

namespace OMA102086

open Finset

variable {L q : ℕ}

def Dset (x y : Fin L → Fin q) : Finset (Fin L) := univ.filter (fun k => x k ≠ y k)
def Cset (x y : Fin L → Fin q) : Finset (Fin L) := univ.filter (fun k => x k = y k)
def Aw (x y w : Fin L → Fin q) : Finset (Fin L) := univ.filter (fun k => x k ≠ y k ∧ w k = x k)
def Bw (x y w : Fin L → Fin q) : Finset (Fin L) := univ.filter (fun k => x k ≠ y k ∧ w k = y k)
def Ew (x y w : Fin L → Fin q) : Finset (Fin L) := univ.filter (fun k => x k = y k ∧ w k ≠ x k)

theorem dist_x_add (x y w : Fin L → Fin q) :
    hammingDist x w + (Aw x y w).card = (Dset x y).card + (Ew x y w).card := by
  simp only [hammingDist, Aw, Dset, Ew, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases h1 : x k = y k <;> by_cases h2 : w k = x k <;> simp_all [eq_comm]

theorem dist_y_add (x y w : Fin L → Fin q) :
    hammingDist y w + (Bw x y w).card = (Dset x y).card + (Ew x y w).card := by
  simp only [hammingDist, Bw, Dset, Ew, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases h1 : x k = y k <;> by_cases h2 : w k = y k <;> simp_all [eq_comm]

theorem Aw_sub (x y w : Fin L → Fin q) : Aw x y w ⊆ Dset x y := by
  intro k; simp only [Aw, Dset, mem_filter, mem_univ, true_and]; exact fun h => h.1

theorem Bw_sub (x y w : Fin L → Fin q) : Bw x y w ⊆ Dset x y \ Aw x y w := by
  intro k
  simp only [Aw, Bw, Dset, mem_filter, mem_univ, true_and, mem_sdiff, not_and]
  intro h
  refine ⟨h.1, fun _ h2 => h.1 ?_⟩
  rw [← h2, h.2]

theorem Ew_sub (x y w : Fin L → Fin q) : Ew x y w ⊆ Cset x y := by
  intro k; simp only [Ew, Cset, mem_filter, mem_univ, true_and]; exact fun h => h.1

theorem card_D_add_C (x y : Fin L → Fin q) : (Dset x y).card + (Cset x y).card = L := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin L)))
    (fun k => x k ≠ y k)
  simp only [card_univ, Fintype.card_fin, not_not] at this
  exact this

theorem D_card (x y : Fin L → Fin q) : (Dset x y).card = hammingDist x y := rfl

/-- The fiber of the map `w ↦ (Ew, Aw, Bw)` over a triple. -/
def tset (x y : Fin L → Fin q) (E A B : Finset (Fin L)) (k : Fin L) : Finset (Fin q) :=
  if k ∈ A then {x k} else if k ∈ B then {y k} else if k ∈ Dset x y then
    (univ.erase (x k)).erase (y k) else if k ∈ E then univ.erase (x k) else {x k}

theorem fiber_eq (x y : Fin L → Fin q) (E A B : Finset (Fin L)) (hE : E ⊆ Cset x y)
    (hA : A ⊆ Dset x y) (hB : B ⊆ Dset x y \ A) :
    univ.filter (fun w => Ew x y w = E ∧ Aw x y w = A ∧ Bw x y w = B) =
      Fintype.piFinset (tset x y E A B) := by
  ext w
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩ k
    simp only [tset, Aw, Bw, Ew, Dset, mem_filter, mem_univ, true_and]
    by_cases h1 : x k = y k <;> by_cases h2 : w k = x k <;> by_cases h3 : w k = y k <;>
      simp_all
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext k
      have hk := h k
      have hEk := @hE k
      have hAk := @hA k
      have hBk := @hB k
      simp only [tset, Ew, Cset, Dset, mem_filter, mem_univ, true_and, mem_sdiff] at hk hEk hAk hBk ⊢
      by_cases h1 : x k = y k <;> by_cases h4 : k ∈ A <;> by_cases h5 : k ∈ B <;>
        by_cases h6 : k ∈ E <;> (try simp_all) <;> exact fun h => h1 h.symm
    · ext k
      have hk := h k
      have hEk := @hE k
      have hAk := @hA k
      have hBk := @hB k
      simp only [tset, Aw, Cset, Dset, mem_filter, mem_univ, true_and, mem_sdiff] at hk hEk hAk hBk ⊢
      by_cases h1 : x k = y k <;> by_cases h4 : k ∈ A <;> by_cases h5 : k ∈ B <;>
        by_cases h6 : k ∈ E <;> (try simp_all) <;> exact fun h => h1 h.symm
    · ext k
      have hk := h k
      have hEk := @hE k
      have hAk := @hA k
      have hBk := @hB k
      simp only [tset, Bw, Cset, Dset, mem_filter, mem_univ, true_and, mem_sdiff] at hk hEk hAk hBk ⊢
      by_cases h1 : x k = y k <;> by_cases h4 : k ∈ A <;> by_cases h5 : k ∈ B <;>
        by_cases h6 : k ∈ E <;> (try simp_all) <;> exact fun h => h1 h.symm

theorem tset_card (x y : Fin L → Fin q) (E A B : Finset (Fin L)) (hE : E ⊆ Cset x y)
    (hA : A ⊆ Dset x y) (hB : B ⊆ Dset x y \ A) (k : Fin L) :
    (tset x y E A B k).card =
      (q - 2) ^ (if k ∈ Dset x y \ (A ∪ B) then 1 else 0) * (q - 1) ^ (if k ∈ E then 1 else 0) := by
  have hEk := @hE k
  have hAk := @hA k
  have hBk := @hB k
  simp only [Cset, Dset, mem_filter, mem_univ, true_and, mem_sdiff] at hEk hAk hBk
  unfold tset
  by_cases h4 : k ∈ A
  · have : k ∉ E := fun h => (hAk h4) (hEk h)
    simp [h4, this]
  by_cases h5 : k ∈ B
  · have : k ∉ E := fun h => (hBk h5).1 (hEk h)
    simp [h4, h5, this]
  by_cases h1 : x k = y k
  · have hD : k ∉ Dset x y := by simp [Dset, h1]
    by_cases h6 : k ∈ E
    · simp [h4, h5, hD, h6, card_erase_of_mem]
    · simp [h4, h5, hD, h6]
  · have hD : k ∈ Dset x y := by simp [Dset, h1]
    have h6 : k ∉ E := fun h => h1 (hEk h)
    have hne : y k ∈ univ.erase (x k) := mem_erase.mpr ⟨fun h => h1 h.symm, mem_univ _⟩
    simp only [h4, h5, hD, h6, if_false, if_true, mem_sdiff, mem_union, or_self, not_false_eq_true,
      and_self, pow_one, pow_zero, mul_one]
    rw [card_erase_of_mem hne, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega

theorem fiber_card (x y : Fin L → Fin q) (E A B : Finset (Fin L)) (hE : E ⊆ Cset x y)
    (hA : A ⊆ Dset x y) (hB : B ⊆ Dset x y \ A) :
    (univ.filter (fun w => Ew x y w = E ∧ Aw x y w = A ∧ Bw x y w = B)).card =
      (q - 2) ^ ((Dset x y).card - A.card - B.card) * (q - 1) ^ E.card := by
  rw [fiber_eq x y E A B hE hA hB, Fintype.card_piFinset]
  rw [prod_congr rfl (fun k _ => tset_card x y E A B hE hA hB k), prod_mul_distrib,
    prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, sum_boole, sum_boole]
  have hdisj : Disjoint A B := by
    rw [disjoint_left]; intro k hk hkB; exact (mem_sdiff.mp (hB hkB)).2 hk
  have hAB : A ∪ B ⊆ Dset x y := union_subset hA (fun k hk => (mem_sdiff.mp (hB hk)).1)
  have h1 : (univ.filter (fun k => k ∈ Dset x y \ (A ∪ B))).card = (Dset x y).card - A.card - B.card := by
    rw [filter_mem_eq_inter, univ_inter, card_sdiff_of_subset hAB, card_union_of_disjoint hdisj]
    omega
  have h2 : (univ.filter (fun k => k ∈ E)).card = E.card := by
    rw [filter_mem_eq_inter, univ_inter]
  simp only [Nat.cast_id] at h1 h2 ⊢
  rw [h1, h2]

theorem fiber_sum (x y : Fin L → Fin q) (G : ℕ → ℕ → ℚ) :
    ∑ w, G (hammingDist x w) (hammingDist y w) =
      ∑ E ∈ (Cset x y).powerset, ∑ A ∈ (Dset x y).powerset, ∑ B ∈ (Dset x y \ A).powerset,
        (((q - 2) ^ ((Dset x y).card - A.card - B.card) * (q - 1) ^ E.card : ℕ) : ℚ) *
          G ((Dset x y).card - A.card + E.card) ((Dset x y).card - B.card + E.card) := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := (Cset x y).powerset) (g := Ew x y)
    (fun w _ => mem_powerset.mpr (Ew_sub x y w))]
  refine sum_congr rfl (fun E hE => ?_)
  rw [← sum_fiberwise_of_maps_to (t := (Dset x y).powerset) (g := Aw x y)
    (fun w _ => mem_powerset.mpr (Aw_sub x y w))]
  refine sum_congr rfl (fun A hA => ?_)
  rw [← sum_fiberwise_of_maps_to (t := ((Dset x y) \ A).powerset) (g := Bw x y) ?_]
  swap
  · intro w hw
    simp only [mem_filter] at hw
    rw [mem_powerset, ← hw.2]
    exact Bw_sub x y w
  refine sum_congr rfl (fun B hB => ?_)
  rw [filter_filter, filter_filter]
  have hval : ∀ w ∈ univ.filter (fun w => Ew x y w = E ∧ Aw x y w = A ∧ Bw x y w = B),
      G (hammingDist x w) (hammingDist y w) =
        G ((Dset x y).card - A.card + E.card) ((Dset x y).card - B.card + E.card) := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    obtain ⟨rfl, rfl, rfl⟩ := hw
    have h1 := dist_x_add x y w
    have h2 := dist_y_add x y w
    have h3 := card_le_card (Aw_sub x y w)
    have h4 := card_le_card ((Bw_sub x y w).trans sdiff_subset)
    congr 1 <;> omega
  rw [sum_congr rfl hval, sum_const, nsmul_eq_mul]
  congr 2
  exact fiber_card x y E A B (mem_powerset.mp hE) (mem_powerset.mp hA) (mem_powerset.mp hB)

theorem pc {β : Type*} (s : Finset β) (f : ℕ → ℚ) :
    ∑ t ∈ s.powerset, f t.card = ∑ m ∈ range (s.card + 1), (s.card.choose m : ℚ) * f m := by
  rw [sum_powerset_apply_card]
  simp [nsmul_eq_mul]

def Fw (q d : ℕ) (G : ℕ → ℕ → ℚ) (e i j : ℕ) : ℚ :=
  (((q - 2) ^ (d - i - j) * (q - 1) ^ e : ℕ) : ℚ) * G (d - i + e) (d - j + e)

theorem fiber_sum2 (x y : Fin L → Fin q) (G : ℕ → ℕ → ℚ) :
    ∑ w, G (hammingDist x w) (hammingDist y w) =
      ∑ e ∈ range (L - hammingDist x y + 1), ((L - hammingDist x y).choose e : ℚ) *
        ∑ i ∈ range (hammingDist x y + 1), ((hammingDist x y).choose i : ℚ) *
          ∑ j ∈ range (hammingDist x y - i + 1), ((hammingDist x y - i).choose j : ℚ) *
            Fw q (hammingDist x y) G e i j := by
  rw [fiber_sum]
  have hC : (Cset x y).card = L - hammingDist x y := by
    have := card_D_add_C x y; rw [D_card] at this; omega
  rw [← hC, ← D_card]
  set d := (Dset x y).card with hd
  have step1 : ∀ E ∈ (Cset x y).powerset, ∀ A ∈ (Dset x y).powerset,
      ∑ B ∈ (Dset x y \ A).powerset,
        (((q - 2) ^ (d - A.card - B.card) * (q - 1) ^ E.card : ℕ) : ℚ) *
          G (d - A.card + E.card) (d - B.card + E.card) =
      ∑ j ∈ range (d - A.card + 1), ((d - A.card).choose j : ℚ) * Fw q d G E.card A.card j := by
    intro E _ A hA
    have hcard : (Dset x y \ A).card = d - A.card := card_sdiff_of_subset (mem_powerset.mp hA)
    have := pc (Dset x y \ A) (fun j => Fw q d G E.card A.card j)
    rw [hcard] at this
    exact this
  rw [sum_congr rfl (fun E hE => sum_congr rfl (fun A hA => step1 E hE A hA))]
  have step2 : ∀ E ∈ (Cset x y).powerset,
      ∑ A ∈ (Dset x y).powerset,
        ∑ j ∈ range (d - A.card + 1), ((d - A.card).choose j : ℚ) * Fw q d G E.card A.card j =
      ∑ i ∈ range (d + 1), (d.choose i : ℚ) *
        ∑ j ∈ range (d - i + 1), ((d - i).choose j : ℚ) * Fw q d G E.card i j := by
    intro E _
    exact pc (Dset x y) (fun i => ∑ j ∈ range (d - i + 1), ((d - i).choose j : ℚ) * Fw q d G E.card i j)
  rw [sum_congr rfl step2]
  exact pc (Cset x y) (fun e => ∑ i ∈ range (d + 1), (d.choose i : ℚ) *
        ∑ j ∈ range (d - i + 1), ((d - i).choose j : ℚ) * Fw q d G e i j)

open OMA.S_mo_102086 in
theorem shell_sum (x : Fin L → Fin q) (g : ℕ → ℚ) :
    ∑ w, g (hammingDist x w) = ∑ e ∈ range (L + 1), (shellSize q L e : ℚ) * g e := by
  have := fiber_sum2 x x (fun s _ => g s)
  simp only [hammingDist_self, Nat.sub_zero, zero_add, range_one, sum_singleton,
    Nat.choose_zero_right, Nat.cast_one, one_mul] at this
  rw [this]
  apply sum_congr rfl
  intro e _
  simp [Fw, shellSize]
  ring

theorem trunc (n r : ℕ) (f : ℕ → ℚ) :
    ∑ e ∈ range (n + 1), (if e ≤ r then f e else 0) = ∑ e ∈ range (min n r + 1), f e := by
  rw [← sum_filter]
  congr 1
  ext e
  simp only [mem_filter, mem_range]
  omega

theorem card_filter_q {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    ((univ.filter p).card : ℚ) = ∑ a, if p a then (1 : ℚ) else 0 := by
  rw [card_filter]; push_cast; rfl

open OMA.S_mo_102086 in
theorem ball_card (r : ℕ) (w : Fin L → Fin q) :
    ((univ.filter (fun c => hammingDist c w ≤ r)).card : ℚ) = (ballVolume q L r : ℚ) := by
  rw [card_filter_q]
  simp_rw [hammingDist_comm _ w]
  rw [shell_sum w (fun e => if e ≤ r then (1 : ℚ) else 0)]
  simp only [mul_ite, mul_one, mul_zero]
  rw [trunc]
  simp [ballVolume]

open OMA.S_mo_102086 in
theorem inner_e (L d r i j : ℕ) (hi : i ≤ d) (hj : j ≤ d - i) :
    ∑ e ∈ range (L - d + 1), ((L - d).choose e : ℚ) * ((d.choose i : ℚ) *
      (((d - i).choose j : ℚ) * Fw q d (fun s t => if s ≤ r ∧ t ≤ r then (1 : ℚ) else 0) e i j)) =
    ((if d - min i j ≤ r then
        d.choose i * (d - i).choose j * (q - 2) ^ (d - i - j) *
          ballVolume q (L - d) (r - (d - min i j)) else 0 : ℕ) : ℚ) := by
  have hiff : ∀ e, (d - i + e ≤ r ∧ d - j + e ≤ r) ↔ (d - min i j ≤ r ∧ e ≤ r - (d - min i j)) := by
    intro e; omega
  simp only [Fw, hiff]
  split_ifs with h
  · simp only [h, true_and]
    have : ∀ e ∈ range (L - d + 1), ((L - d).choose e : ℚ) * ((d.choose i : ℚ) *
        (((d - i).choose j : ℚ) * ((((q - 2) ^ (d - i - j) * (q - 1) ^ e : ℕ) : ℚ) *
          (if e ≤ r - (d - min i j) then (1 : ℚ) else 0)))) =
        if e ≤ r - (d - min i j) then
          ((d.choose i * (d - i).choose j * (q - 2) ^ (d - i - j) : ℕ) : ℚ) *
            (((L - d).choose e * (q - 1) ^ e : ℕ) : ℚ) else 0 := by
      intro e _
      split_ifs <;> push_cast <;> ring
    rw [sum_congr rfl this, trunc, ← mul_sum]
    simp only [ballVolume, shellSize]
    push_cast
    ring
  · simp [h]

open OMA.S_mo_102086 in
theorem inter_card (r : ℕ) (x y : Fin L → Fin q) :
    ((univ.filter (fun c => hammingDist x c ≤ r ∧ hammingDist y c ≤ r)).card : ℚ) =
      (intersectionVolume q L r (hammingDist x y) : ℚ) := by
  rw [card_filter_q, fiber_sum2 x y (fun s t => if s ≤ r ∧ t ≤ r then (1 : ℚ) else 0)]
  simp only [mul_sum]
  rw [sum_comm]
  unfold intersectionVolume
  push_cast
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hi' : i ≤ hammingDist x y := by rw [mem_range] at hi; omega
  have hj' : j ≤ hammingDist x y - i := by rw [mem_range] at hj; omega
  rw [inner_e L (hammingDist x y) r i j hi' hj']
  push_cast
  rfl

theorem pi_count {W : Type*} [Fintype W] [DecidableEq W] (m : ℕ) (P : W → Prop) [DecidablePred P] :
    (univ.filter (fun s : Fin m → W => ∀ i, P (s i))).card = (univ.filter P).card ^ m := by
  have : univ.filter (fun s : Fin m → W => ∀ i, P (s i)) =
      Fintype.piFinset (fun _ : Fin m => univ.filter P) := by
    ext s; simp [Fintype.mem_piFinset]
  rw [this, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]

theorem card_word : Fintype.card (Fin L → Fin q) = q ^ L := by simp

theorem far_card (r : ℕ) (w : Fin L → Fin q) :
    ((univ.filter (fun c => r < hammingDist c w)).card : ℚ) =
      (q ^ L : ℕ) - (OMA.S_mo_102086.ballVolume q L r : ℚ) := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin L → Fin q)))
    (fun c => hammingDist c w ≤ r)
  rw [card_univ, card_word] at h
  have h2 : univ.filter (fun c : Fin L → Fin q => ¬ hammingDist c w ≤ r) =
      univ.filter (fun c => r < hammingDist c w) := by
    ext c; simp
  rw [h2] at h
  rw [← ball_card r w, ← h]
  push_cast
  ring

theorem farfar_card (r : ℕ) (w w' : Fin L → Fin q) :
    ((univ.filter (fun c => r < hammingDist c w ∧ r < hammingDist c w')).card : ℚ) =
      (q ^ L : ℕ) - 2 * (OMA.S_mo_102086.ballVolume q L r : ℚ) +
        (OMA.S_mo_102086.intersectionVolume q L r (hammingDist w w') : ℚ) := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin L → Fin q)))
    (fun c => hammingDist c w ≤ r ∨ hammingDist c w' ≤ r)
  rw [card_univ, card_word] at h
  have h2 : univ.filter (fun c : Fin L → Fin q => ¬ (hammingDist c w ≤ r ∨ hammingDist c w' ≤ r)) =
      univ.filter (fun c => r < hammingDist c w ∧ r < hammingDist c w') := by
    ext c; simp
  rw [h2] at h
  have h3 := card_union_add_card_inter (univ.filter (fun c : Fin L → Fin q => hammingDist c w ≤ r))
    (univ.filter (fun c => hammingDist c w' ≤ r))
  rw [← filter_or, ← filter_and] at h3
  have h4 : univ.filter (fun c : Fin L → Fin q => hammingDist c w ≤ r ∧ hammingDist c w' ≤ r) =
      univ.filter (fun c => hammingDist w c ≤ r ∧ hammingDist w' c ≤ r) := by
    ext c; simp [hammingDist_comm]
  rw [h4] at h3
  have h5 := inter_card r w w'
  have h6 := ball_card r w
  have h7 := ball_card r w'
  have h3' : ((univ.filter (fun c : Fin L → Fin q => hammingDist c w ≤ r ∨ hammingDist c w' ≤ r)).card : ℚ) +
      ((univ.filter (fun c => hammingDist w c ≤ r ∧ hammingDist w' c ≤ r)).card : ℚ) =
      ((univ.filter (fun c : Fin L → Fin q => hammingDist c w ≤ r)).card : ℚ) +
      ((univ.filter (fun c : Fin L → Fin q => hammingDist c w' ≤ r)).card : ℚ) := by
    exact_mod_cast h3
  have h' : ((univ.filter (fun c => r < hammingDist c w ∧ r < hammingDist c w')).card : ℚ) +
      ((univ.filter (fun c : Fin L → Fin q => hammingDist c w ≤ r ∨ hammingDist c w' ≤ r)).card : ℚ) =
      ((q ^ L : ℕ) : ℚ) := by
    rw [add_comm]; exact_mod_cast h
  rw [h5, h6, h7] at h3'
  linarith

theorem sum_unc (r m : ℕ) :
    ∑ s : Fin m → (Fin L → Fin q),
      ((univ.filter (fun w => ∀ i, r < hammingDist (s i) w)).card : ℚ) =
      ((q ^ L : ℕ) : ℚ) * (((q ^ L : ℕ) : ℚ) - (OMA.S_mo_102086.ballVolume q L r : ℚ)) ^ m := by
  calc ∑ s : Fin m → (Fin L → Fin q),
      ((univ.filter (fun w => ∀ i, r < hammingDist (s i) w)).card : ℚ)
      = ∑ s : Fin m → (Fin L → Fin q), ∑ w : Fin L → Fin q,
          (if ∀ i, r < hammingDist (s i) w then (1 : ℚ) else 0) :=
        sum_congr rfl (fun s _ => card_filter_q _)
    _ = ∑ w : Fin L → Fin q, ∑ s : Fin m → (Fin L → Fin q),
          (if ∀ i, r < hammingDist (s i) w then (1 : ℚ) else 0) := sum_comm
    _ = ∑ w : Fin L → Fin q,
          ((univ.filter (fun s : Fin m → (Fin L → Fin q) => ∀ i, r < hammingDist (s i) w)).card : ℚ) :=
        sum_congr rfl (fun w _ => (card_filter_q _).symm)
    _ = ∑ w : Fin L → Fin q, (((q ^ L : ℕ) : ℚ) - (OMA.S_mo_102086.ballVolume q L r : ℚ)) ^ m := by
        apply sum_congr rfl
        intro w _
        rw [pi_count m (fun c => r < hammingDist c w)]
        push_cast
        rw [far_card r w]
        push_cast
        rfl
    _ = _ := by rw [sum_const, card_univ, card_word, nsmul_eq_mul]

open OMA.S_mo_102086 in
theorem sum_unc_sq (r m : ℕ) :
    ∑ s : Fin m → (Fin L → Fin q),
      ((univ.filter (fun w => ∀ i, r < hammingDist (s i) w)).card : ℚ) ^ 2 =
      ((q ^ L : ℕ) : ℚ) * ∑ e ∈ range (L + 1), (shellSize q L e : ℚ) *
        (((q ^ L : ℕ) : ℚ) - 2 * (ballVolume q L r : ℚ) + (intersectionVolume q L r e : ℚ)) ^ m := by
  calc ∑ s : Fin m → (Fin L → Fin q),
      ((univ.filter (fun w => ∀ i, r < hammingDist (s i) w)).card : ℚ) ^ 2
      = ∑ s : Fin m → (Fin L → Fin q), ∑ w : Fin L → Fin q, ∑ w' : Fin L → Fin q,
          (if (∀ i, r < hammingDist (s i) w) ∧ (∀ i, r < hammingDist (s i) w') then (1 : ℚ)
            else 0) := by
        apply sum_congr rfl
        intro s _
        rw [card_filter_q, sq, sum_mul_sum]
        simp only [ite_zero_mul_ite_zero, mul_one]
    _ = ∑ w : Fin L → Fin q, ∑ w' : Fin L → Fin q, ∑ s : Fin m → (Fin L → Fin q),
          (if (∀ i, r < hammingDist (s i) w) ∧ (∀ i, r < hammingDist (s i) w') then (1 : ℚ)
            else 0) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro w _
        rw [sum_comm]
    _ = ∑ w : Fin L → Fin q, ∑ w' : Fin L → Fin q,
          (((q ^ L : ℕ) : ℚ) - 2 * (ballVolume q L r : ℚ) +
            (intersectionVolume q L r (hammingDist w w') : ℚ)) ^ m := by
        apply sum_congr rfl
        intro w _
        apply sum_congr rfl
        intro w' _
        rw [← card_filter_q]
        have : univ.filter (fun s : Fin m → (Fin L → Fin q) =>
            (∀ i, r < hammingDist (s i) w) ∧ (∀ i, r < hammingDist (s i) w')) =
            univ.filter (fun s : Fin m → (Fin L → Fin q) =>
              ∀ i, r < hammingDist (s i) w ∧ r < hammingDist (s i) w') := by
          ext s; simp [forall_and]
        rw [this, pi_count m (fun c => r < hammingDist c w ∧ r < hammingDist c w')]
        push_cast
        rw [farfar_card r w w']
        push_cast
        rfl
    _ = ∑ w : Fin L → Fin q, ∑ e ∈ range (L + 1), (shellSize q L e : ℚ) *
          (((q ^ L : ℕ) : ℚ) - 2 * (ballVolume q L r : ℚ) + (intersectionVolume q L r e : ℚ)) ^ m := by
        apply sum_congr rfl
        intro w _
        exact shell_sum w (fun e => (((q ^ L : ℕ) : ℚ) - 2 * (ballVolume q L r : ℚ) +
          (intersectionVolume q L r e : ℚ)) ^ m)
    _ = _ := by rw [sum_const, card_univ, card_word, nsmul_eq_mul]

theorem cov_eq (r m : ℕ) (s : Fin m → (Fin L → Fin q)) :
    (OMA.S_mo_102086.coveredSize r s : ℚ) =
      ((q ^ L : ℕ) : ℚ) - ((univ.filter (fun w => ∀ i, r < hammingDist (s i) w)).card : ℚ) := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin L → Fin q)))
    (fun w => ∃ i, hammingDist (s i) w ≤ r)
  rw [card_univ, card_word] at h
  have h2 : univ.filter (fun w : Fin L → Fin q => ¬ ∃ i, hammingDist (s i) w ≤ r) =
      univ.filter (fun w => ∀ i, r < hammingDist (s i) w) := by
    ext w; simp
  rw [h2] at h
  unfold OMA.S_mo_102086.coveredSize
  rw [← h]
  push_cast
  ring

theorem var_id {α : Type*} [Fintype α] (u : α → ℚ) (N : ℚ) (hK : (Fintype.card α : ℚ) ≠ 0) :
    (∑ s, ((N - u s) - (∑ t, (N - u t)) / (Fintype.card α : ℚ)) ^ 2) / (Fintype.card α : ℚ) =
      (∑ s, u s ^ 2) / (Fintype.card α : ℚ) - ((∑ s, u s) / (Fintype.card α : ℚ)) ^ 2 := by
  set K : ℚ := (Fintype.card α : ℚ) with hKdef
  set ν : ℚ := (∑ s, u s) / K with hν
  have h1 : (∑ t, (N - u t)) / K = N - ν := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hν, ← hKdef]
    field_simp
  rw [h1]
  have h2 : ∀ s, ((N - u s) - (N - ν)) ^ 2 = u s ^ 2 - 2 * ν * u s + ν ^ 2 := by intro s; ring
  simp_rw [h2]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  have h3 : (∑ s, u s) = ν * K := by rw [hν]; field_simp
  rw [h3]
  field_simp
  rw [hKdef]
  ring

theorem card_sample (m : ℕ) :
    (Fintype.card (Fin m → (Fin L → Fin q)) : ℚ) = ((q ^ L : ℕ) : ℚ) ^ m := by
  simp

end OMA102086

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_102086.main := by
  intro q L r m hq
  dsimp only
  have hN : ((q ^ L : ℕ) : ℚ) ≠ 0 := by positivity
  have hK : ((q ^ L : ℕ) : ℚ) ^ m ≠ 0 := pow_ne_zero _ hN
  have hcov : ∀ s : OMA.S_mo_102086.Sample q L m, (OMA.S_mo_102086.coveredSize r s : ℚ) =
      ((q ^ L : ℕ) : ℚ) - ((univ.filter (fun w => ∀ i, r < hammingDist (s i) w)).card : ℚ) :=
    fun s => OMA102086.cov_eq r m s
  set N : ℚ := ((q ^ L : ℕ) : ℚ) with hNdef
  set V : ℚ := (OMA.S_mo_102086.ballVolume q L r : ℚ) with hVdef
  have hmean : OMA.S_mo_102086.meanCoverage q L r m = N - N * (N - V) ^ m / N ^ m := by
    unfold OMA.S_mo_102086.meanCoverage OMA.S_mo_102086.uniformAverage
    simp_rw [hcov]
    rw [sum_sub_distrib, OMA102086.sum_unc r m, sum_const, card_univ, nsmul_eq_mul,
      OMA102086.card_sample m, ← hNdef, ← hVdef]
    field_simp
  have hmiss : 1 - V / N = (N - V) / N := by field_simp
  refine ⟨?_, ?_⟩
  · rw [hmean, hmiss, div_pow]
    field_simp
  · have hvar : OMA.S_mo_102086.varianceCoverage q L r m =
        (∑ s : OMA.S_mo_102086.Sample q L m,
          ((univ.filter (fun w => ∀ i, r < hammingDist (s i) w)).card : ℚ) ^ 2) / N ^ m -
        ((∑ s : OMA.S_mo_102086.Sample q L m,
          ((univ.filter (fun w => ∀ i, r < hammingDist (s i) w)).card : ℚ)) / N ^ m) ^ 2 := by
      unfold OMA.S_mo_102086.varianceCoverage OMA.S_mo_102086.meanCoverage
        OMA.S_mo_102086.uniformAverage
      simp_rw [hcov]
      rw [← OMA102086.card_sample m]
      exact OMA102086.var_id _ N (by rw [OMA102086.card_sample m]; exact hK)
    rw [hvar, OMA102086.sum_unc_sq r m, OMA102086.sum_unc r m, hmiss]
    have hterm : ∀ e ∈ range (L + 1), (OMA.S_mo_102086.shellSize q L e : ℚ) *
        (1 - (2 * V - (OMA.S_mo_102086.intersectionVolume q L r e : ℚ)) / N) ^ m =
        (OMA.S_mo_102086.shellSize q L e : ℚ) *
          (N - 2 * V + (OMA.S_mo_102086.intersectionVolume q L r e : ℚ)) ^ m / N ^ m := by
      intro e _
      rw [show 1 - (2 * V - (OMA.S_mo_102086.intersectionVolume q L r e : ℚ)) / N =
        (N - 2 * V + (OMA.S_mo_102086.intersectionVolume q L r e : ℚ)) / N by field_simp; ring,
        div_pow, mul_div_assoc]
    rw [sum_congr rfl hterm, ← sum_div, div_pow, pow_mul, ← hNdef, ← hVdef]
    simp only [div_pow, ← pow_mul]
    field_simp
    ring
