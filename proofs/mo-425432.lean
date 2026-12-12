import OMAStatements.S_mo_425432
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Sharp online cost of a dense Kalman update

Source: https://mathoverflow.net/questions/425432
Credit: @MacChan1203

Pairing the two possible orders of the latent signal and the noise gives
an exact excess-risk identity. Hence all optimal estimators agree on every
observable input. We can charge the first output for reading every coordinate
and each subsequent output for one new scalar, even with nonlinear gates.
-/

open OMA.S_mo_425432 Finset

namespace OMA.OnlineUpdate

variable {n : ℕ}

lemma undo (r : Fin n) (y : Vec n) : sensor r (fun i => 2 * gain r y i) = y := by
  have diff (j : Fin n) :
      2 * gain r y j - 2 * gain r y r = 2 * (y j - if j = r then y j else 0) := by
    by_cases h : j = r <;> simp [gain, h]
    ring
  funext i
  by_cases h : i = r
  · subst i
    simp only [sensor, diff]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp [gain]
    ring
  · simp only [sensor, if_neg h, diff]
    ring

lemma dense (r : Fin n) (y : Vec n) (i : Fin n) : gain r y i =
    ∑ j, (if i ≠ r ∧ j = i then (2 : ℝ) else 1) * y j := by
  by_cases h : i = r
  · simp [gain, h]
  have term (j : Fin n) : (if i ≠ r ∧ j = i then (2 : ℝ) else 1) * y j =
      y j + if j = i then y j else 0 := by
    by_cases he : j = i <;> simp [h, he]
    ring
  simp only [term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [gain, h]

lemma swap_reading (u v : Atom n) : reading v u = reading u v := by
  funext i
  simp [reading, add_comm]

lemma midpoint (r : Fin n) (u v : Atom n) (i : Fin n) :
    state r u i + state r v i = 2 * gain r (reading u v) i := by
  by_cases h : i = r <;> simp [state, gain, reading, h, Finset.sum_add_distrib] <;> ring

lemma decompose (r : Fin n) (f : Vec n → Vec n) :
    risk r f = risk r (gain r) +
      ∑ u : Atom n, ∑ v : Atom n, ∑ i : Fin n,
        (f (reading u v) i - gain r (reading u v) i)^2 := by
  let L := fun (g : Vec n → Vec n) (u v : Atom n) (i : Fin n) =>
    (g (reading u v) i - state r u i)^2
  have symmRisk (g : Vec n → Vec n) : 2 * risk r g =
      ∑ u : Atom n, ∑ v : Atom n, ∑ i : Fin n, (L g u v i + L g v u i) := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun u v => ∑ i, L g v u i)]
    exact two_mul _
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [symmRisk, mul_add, symmRisk]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun i _ => ?_
  simp only [L, swap_reading u v]
  have eq : state r v i = 2 * gain r (reading u v) i - state r u i := by
    linarith only [midpoint r u v i]
  rw [eq]
  ring

lemma loss (r : Fin n) (f : Vec n → Vec n) :
    risk r (gain r) ≤ risk r f ∧
    (risk r f ≤ risk r (gain r) → ∀ u v i, f (reading u v) i = gain r (reading u v) i) := by
  let L := fun (u v : Atom n) (i : Fin n) =>
    (f (reading u v) i - gain r (reading u v) i)^2
  have pos (u v : Atom n) (i : Fin n) : 0 ≤ L u v i := sq_nonneg _
  have pos1 (u v : Atom n) : 0 ≤ ∑ i, L u v i := sum_nonneg fun i _ => pos u v i
  have pos2 (u : Atom n) : 0 ≤ ∑ v, ∑ i, L u v i := sum_nonneg fun v _ => pos1 u v
  have pos3 : 0 ≤ ∑ u, ∑ v, ∑ i, L u v i := sum_nonneg fun u _ => pos2 u
  rw [decompose r f]
  refine ⟨le_add_of_nonneg_right pos3, ?_⟩
  intro h u v i
  have z : ∑ u, ∑ v, ∑ i, L u v i = 0 := le_antisymm (by unfold L; linarith only [h]) pos3
  have zu := (sum_eq_zero_iff_of_nonneg fun a _ => pos2 a).mp z u (mem_univ u)
  have zv := (sum_eq_zero_iff_of_nonneg fun b _ => pos1 u b).mp zu v (mem_univ v)
  have zi := (sum_eq_zero_iff_of_nonneg fun j _ => pos u v j).mp zv i (mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp zi)

/-- Observation vectors 2e_j and zero distinguish dependence on input j. -/
def responds (w : Wire n) (j : Fin n) : Prop :=
  w (j, true) (j, true) ≠ w (j, true) (j, false)

/-- Tracing a set of requested wires backwards through a gate replaces at most
one wire by two. This counts distinct input coordinates even with sharing. -/
lemma boundary {k : ℕ} {F : Set (Wire n)} (pr : Program n k F) (s : Finset (Wire n))
    (hs : ∀ w ∈ s, w ∈ F) :
    ∃ t : Finset (Fin n), t.card ≤ k + s.card ∧
      ∀ w ∈ s, ∀ j, responds w j → j ∈ t := by
  classical
  induction pr generalizing s with
  | start =>
    induction s using Finset.induction_on with
    | empty => exact ⟨∅, by simp, by simp⟩
    | @insert w s hw ih =>
      obtain ⟨t, ht, hdep⟩ := ih fun a ha => hs a (mem_insert_of_mem ha)
      rw [card_insert_of_notMem hw]
      rcases hs w (mem_insert_self _ _) with ⟨i, rfl⟩ | ⟨c, rfl⟩
      · refine ⟨insert i t, by have := card_insert_le i t; omega, ?_⟩
        intro a ha j hj
        rcases mem_insert.mp ha with rfl | ha
        · by_cases he : j = i
          · simp [he]
          · exact False.elim (hj (by simp [input, reading, unitVec, he]))
        · exact mem_insert_of_mem (hdep a ha j hj)
      · refine ⟨t, by omega, ?_⟩
        intro a ha j hj
        rcases mem_insert.mp ha with rfl | ha
        · exact False.elim (hj rfl)
        · exact hdep a ha j hj
  | @step k F prev x y hx hy op ih =>
    let w : Wire n := fun u v => op (x u v) (y u v)
    have back : ∀ z ∈ s.erase w, z ∈ F := by
      intro z hz
      obtain ⟨hne, hzs⟩ := mem_erase.mp hz
      exact (Set.mem_insert_iff.mp (hs z hzs)).resolve_left hne
    by_cases hw : w ∈ s
    · let q := insert x (insert y (s.erase w))
      have hq : ∀ z ∈ q, z ∈ F := by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact hx
        rcases mem_insert.mp hz with rfl | hz
        · exact hy
        · exact back z hz
      obtain ⟨t, ht, hdep⟩ := ih q hq
      refine ⟨t, ?_, ?_⟩
      · have := card_erase_add_one hw
        have := card_insert_le y (s.erase w)
        have := card_insert_le x (insert y (s.erase w))
        unfold q at ht
        omega
      · intro z hz j hj
        by_cases he : z = w
        · subst z
          by_contra hjt
          have ex := not_not.mp (mt (hdep x (by simp [q]) j) hjt)
          have ey := not_not.mp (mt (hdep y (by simp [q]) j) hjt)
          exact hj (congrArg₂ op ex ey)
        · exact hdep z (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨he, hz⟩))) j hj
    · rw [erase_eq_of_notMem hw] at back
      obtain ⟨t, ht, hdep⟩ := ih s back
      exact ⟨t, by omega, hdep⟩

lemma first_cost {k : ℕ} {F : Set (Wire n)} (pr : Program n k F) {w : Wire n}
    (hw : w ∈ F) (full : ∀ j, responds w j) : n ≤ k + 1 := by
  classical
  obtain ⟨t, ht, hdep⟩ := boundary pr {w} (by simpa using hw)
  have all : (univ : Finset (Fin n)) ⊆ t := fun j _ => hdep w (by simp) j (full j)
  have h := card_le_card all
  simp only [card_univ, Fintype.card_fin, card_singleton] at h ht
  omega

/-- The first fully dependent result costs at least n-1 gates.
Each distinct further result needs another gate. -/
lemma output_count {k : ℕ} {F : Set (Wire n)} (pr : Program n k F)
    (s : Finset (Wire n)) (hs : ∀ w ∈ s, w ∈ F)
    (full : ∀ w ∈ s, ∀ j, responds w j) (hn : 3 ≤ n) :
    s.card ≤ k + 2 - n := by
  classical
  induction pr generalizing s with
  | start =>
    by_cases h : s.Nonempty
    · obtain ⟨w, hw⟩ := h
      have := first_cost (Program.start (n := n)) (hs w hw) (full w hw)
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  | @step k F prev x y hx hy op ih =>
    let w : Wire n := fun u v => op (x u v) (y u v)
    have back : ∀ z ∈ s.erase w, z ∈ F := by
      intro z hz
      obtain ⟨hne, hzs⟩ := mem_erase.mp hz
      exact (Set.mem_insert_iff.mp (hs z hzs)).resolve_left hne
    have h := ih (s.erase w) back (fun z hz => full z (mem_erase.mp hz).2)
    by_cases hw : w ∈ s
    · have := first_cost (Program.step prev hx hy op) (hs w hw) (full w hw)
      have := card_erase_add_one hw
      omega
    · rw [erase_eq_of_notMem hw] at h
      omega

def answer (r i : Fin n) : Wire n := fun u v => gain r (reading u v) i

lemma diagonal (r i j : Fin n) :
    answer r i (j, true) (j, true) = 2 + if i ≠ r ∧ j = i then 2 else 0 := by
  have pair (k : Fin n) : reading (j, true) (j, true) k =
      if j = k then (2 : ℝ) else 0 := by
    by_cases hj : j = k <;> simp [reading, unitVec, hj]
    norm_num
  by_cases hi : i = r <;> simp [answer, gain, pair, hi]

lemma every_input (r i j : Fin n) : responds (answer r i) j := by
  have cancel (k : Fin n) : reading (j, true) (j, false) k = 0 := by
    by_cases hj : j = k <;> simp [reading, unitVec, hj]
  unfold responds
  rw [diagonal]
  simp only [answer, gain, cancel, sum_const_zero, ite_self, add_zero]
  split <;> norm_num

lemma distinct (r : Fin n) : Function.Injective (answer r) := by
  intro i j he
  by_contra ne
  by_cases hr : i = r
  · have hj : j ≠ r := by exact fun h => ne (hr.trans h.symm)
    have h := congrArg (fun w : Wire n => w (j, true) (j, true)) he
    norm_num [diagonal, hr, hj] at h
  · have h := congrArg (fun w : Wire n => w (i, true) (i, true)) he
    norm_num [diagonal, hr, ne] at h

lemma lower (r : Fin n) (hn : 3 ≤ n) (f : Vec n → Vec n)
    (hopt : risk r f ≤ risk r (gain r)) (k : ℕ) (hc : cost f k) :
    2 * n - 2 ≤ k := by
  classical
  obtain ⟨F, pr, hav⟩ := hc
  have out (i : Fin n) : answer r i ∈ F := by
    have he : (fun u v => f (reading u v) i) = answer r i :=
      funext fun u => funext fun v => (loss r f).2 hopt u v i
    rw [← he]
    exact hav i
  have count := output_count pr (univ.image (answer r))
    (by intro w hw; obtain ⟨i, _, rfl⟩ := mem_image.mp hw; exact out i)
    (by intro w hw; obtain ⟨i, _, rfl⟩ := mem_image.mp hw; exact every_input r i) hn
  rw [card_image_of_injective _ (distinct r), card_univ, Fintype.card_fin] at count
  omega

/-- Every optimal output still depends on every input. A row-wise
implementation has to pay the first-output cost separately on each row. -/
lemma independent_cost (r : Fin n) (f : Vec n → Vec n)
    (hopt : risk r f ≤ risk r (gain r)) (t : Fin n → ℕ) (sep : separate f t) :
    n * (n - 1) ≤ ∑ i, t i := by
  have each (i : Fin n) : n - 1 ≤ t i := by
    obtain ⟨F, pr, hout⟩ := sep i
    have he : (fun u v => f (reading u v) i) = answer r i :=
      funext fun u => funext fun v => (loss r f).2 hopt u v i
    rw [he] at hout
    have := first_cost pr hout (every_input r i)
    omega
  calc
    n * (n - 1) = ∑ _i : Fin n, (n - 1) := by simp
    _ ≤ ∑ i, t i := sum_le_sum fun i _ => each i

def subtotal (s : Finset (Fin n)) : Wire n :=
  fun u v => ∑ j ∈ s, reading u v j

lemma sum_program (s : Finset (Fin n)) (hne : s.Nonempty) :
    ∃ F, Program n (s.card - 1) F ∧ initial n ⊆ F ∧ subtotal s ∈ F := by
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert i s hi ih =>
    by_cases h : s.Nonempty
    · obtain ⟨F, pr, hf, ht⟩ := ih h
      have hin : input i ∈ F := hf (Or.inl ⟨i, rfl⟩)
      have he : subtotal (insert i s) =
          fun u v => input i u v + subtotal s u v := by
        funext u v
        simp [subtotal, input, sum_insert hi]
      have sz : (insert i s).card - 1 = s.card - 1 + 1 := by
        rw [card_insert_of_notMem hi]
        have := card_pos.mpr h
        omega
      rw [sz, he]
      exact ⟨_, Program.step pr hin ht (· + ·), fun _ hz => Or.inr (hf hz), Or.inl rfl⟩
    · rw [not_nonempty_iff_eq_empty.mp h]
      have he : subtotal ({i} : Finset (Fin n)) = input i := by
        funext u v
        simp [subtotal, input]
      exact ⟨initial n, by simpa using (Program.start (n := n)), Set.Subset.rfl,
        Or.inl ⟨i, he⟩⟩

lemma finish_program (r : Fin n) {k : ℕ} {F : Set (Wire n)} (pr : Program n k F)
    (hf : initial n ⊆ F) (ht : subtotal univ ∈ F)
    (s : Finset (Fin n)) (hr : r ∉ s) :
    ∃ G, Program n (k + s.card) G ∧ F ⊆ G ∧ ∀ i ∈ s, answer r i ∈ G := by
  induction s using Finset.induction_on with
  | empty => exact ⟨F, by simpa using pr, Set.Subset.rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨G, prog, sub, doneS⟩ := ih (fun h => hr (mem_insert_of_mem h))
    have hne : i ≠ r := fun h => hr (by simp [h])
    have hin : input i ∈ G := sub (hf (Or.inl ⟨i, rfl⟩))
    have he : answer r i = fun u v => subtotal univ u v + input i u v := by
      funext u v
      simp [answer, gain, hne, subtotal, input]
    rw [card_insert_of_notMem hi, ← Nat.add_assoc]
    refine ⟨_, Program.step prog (sub ht) hin (· + ·), fun _ hz => Or.inr (sub hz), ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact Or.inl he
    · exact Or.inr (doneS j hj)

lemma upper (r : Fin n) : cost (gain r) (2 * n - 2) := by
  have hu : (univ : Finset (Fin n)).Nonempty := ⟨r, mem_univ _⟩
  obtain ⟨F, pr, hf, ht⟩ := sum_program _ hu
  obtain ⟨G, prog, sub, out⟩ :=
    finish_program r pr hf ht (univ.erase r) (notMem_erase _ _)
  rw [card_erase_of_mem (mem_univ r), card_univ, Fintype.card_fin] at prog
  rw [show 2 * n - 2 = n - 1 + (n - 1) by omega]
  refine ⟨G, prog, ?_⟩
  intro i
  by_cases h : i = r
  · subst i
    have he : (fun u v => gain r (reading u v) r) = subtotal univ := by
      funext u v
      simp [gain, subtotal]
    rw [he]
    exact sub ht
  · exact out i (mem_erase.mpr ⟨h, mem_univ i⟩)

end OMA.OnlineUpdate

open OMA.OnlineUpdate

theorem OMA.solution : type_of% @OMA.S_mo_425432.main := by
  intro n r hn
  refine ⟨undo r, dense r, fun f => (loss r f).1, upper r, lower r hn, independent_cost r, ?_⟩
  have h := Nat.mul_le_mul_right (n - 1) hn
  omega
