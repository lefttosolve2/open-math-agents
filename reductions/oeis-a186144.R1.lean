import OMAStatements.S_oeis_a186144

namespace OMA.R_oeis_a186144_R1

open OMA.S_oeis_a186144 hiding dist
open Equiv

private theorem mem_ball {n k : ℕ} {σ : Perm (Fin n)} :
    σ ∈ Nat.rec (motive := fun _ => Finset (Perm (Fin n))) {1}
      (fun _ S => S ∪ S.image (fun x => t n * x) ∪ S.image (fun x => finRotate n * x)) k ↔
      ∃ w : List (Perm (Fin n)), w.length ≤ k ∧
        (∀ g ∈ w, g = t n ∨ g = finRotate n) ∧ w.prod = σ := by
  induction k generalizing σ with
  | zero =>
    constructor
    · intro h
      have eq : σ = 1 := Finset.mem_singleton.mp h
      exact ⟨[], by simp, by simp, eq.symm⟩
    · rintro ⟨w, hw, _, rfl⟩
      have empty : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      subst w
      simp
  | succ k ih =>
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ((h | ⟨τ, h, rfl⟩) | ⟨τ, h, rfl⟩)
      · obtain ⟨w, size, letters, rfl⟩ := ih.mp h
        exact ⟨w, size.trans (Nat.le_succ _), letters, rfl⟩
      · obtain ⟨w, size, letters, rfl⟩ := ih.mp h
        refine ⟨t n :: w, by simpa using Nat.succ_le_succ size, ?_, rfl⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact Or.inl rfl
        · exact letters _ hg
      · obtain ⟨w, size, letters, rfl⟩ := ih.mp h
        refine ⟨finRotate n :: w, by simpa using Nat.succ_le_succ size, ?_, rfl⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hg
        · exact Or.inr rfl
        · exact letters _ hg
    · rintro ⟨w, size, letters, rfl⟩
      cases w with
      | nil =>
        exact Or.inl (Or.inl (ih.mpr ⟨[], by simp, by simp, rfl⟩))
      | cons g w =>
        have tail : w.length ≤ k := by simpa using size
        have word := ih.mpr ⟨w, tail, fun x hx => letters x (List.mem_cons_of_mem _ hx), rfl⟩
        rcases letters g (by simp) with rfl | rfl
        · exact Or.inl (Or.inr ⟨w.prod, word, rfl⟩)
        · exact Or.inr ⟨w.prod, word, rfl⟩

private theorem dist_of_word {n k : ℕ} {σ : Perm (Fin n)}
    (h : ∃ w : List (Perm (Fin n)), w.length ≤ k ∧
      (∀ g ∈ w, g = t n ∨ g = finRotate n) ∧ w.prod = σ) : S_oeis_a186144.dist n σ ≤ k := by
  obtain ⟨w, size, gen, prod⟩ := h
  unfold S_oeis_a186144.dist
  exact (Nat.sInf_le (show w.length ∈ {j | ∃ l : List (Perm (Fin n)), l.length = j ∧
    (∀ g ∈ l, g = t n ∨ g = finRotate n) ∧ l.prod = σ} from ⟨w, rfl, gen, prod⟩)).trans size

private theorem word_of_dist {n k : ℕ} {σ : Perm (Fin n)} (bound : S_oeis_a186144.dist n σ ≤ k)
    (h : ∃ w : List (Perm (Fin n)), (∀ g ∈ w, g = t n ∨ g = finRotate n) ∧ w.prod = σ) :
    ∃ w : List (Perm (Fin n)), w.length ≤ k ∧
      (∀ g ∈ w, g = t n ∨ g = finRotate n) ∧ w.prod = σ := by
  obtain ⟨w, gen, prod⟩ := h
  have ne : {j | ∃ l : List (Perm (Fin n)), l.length = j ∧
    (∀ g ∈ l, g = t n ∨ g = finRotate n) ∧ l.prod = σ}.Nonempty := ⟨w.length, w, rfl, gen, prod⟩
  obtain ⟨l, len, hl, hprod⟩ := Nat.sInf_mem ne
  exact ⟨l, len.trans_le bound, hl, hprod⟩

/-- Saturation by the directed diameter bound of Uskov et al. (Hexagon 2611.00039v1). -/
def H1 : Prop :=
  ∀ n : ℕ, 4 < n →
    let d := (3 * n ^ 2 + (if Even n then 12 else 9) - 8 * n) / 4
    Nat.rec (motive := fun _ => Finset (Perm (Fin n))) {1}
      (fun _ S => S ∪ S.image (fun x => t n * x) ∪ S.image (fun x => finRotate n * x)) d = Finset.univ

/-- Count the permutations still missing from the ball one round earlier. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n →
    let d := (3 * n ^ 2 + (if Even n then 12 else 9) - 8 * n) / 4
    (Finset.univ \ Nat.rec (motive := fun _ => Finset (Perm (Fin n))) {1}
      (fun _ S => S ∪ S.image (fun x => t n * x) ∪ S.image (fun x => finRotate n * x)) (d - 1)).card =
      if Even n then 1 else 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a186144.main := by
  classical
  intro saturated missing n hn
  let d := (3 * n ^ 2 + (if Even n then 12 else 9) - 8 * n) / 4
  let ball := Nat.rec (motive := fun _ => Finset (Perm (Fin n))) {1}
    (fun _ S => S ∪ S.image (fun x => t n * x) ∪ S.image (fun x => finRotate n * x))
  have full : ball d = Finset.univ := saturated n hn
  have counted : (Finset.univ \ ball (d - 1)).card = if Even n then 1 else 2 := missing n hn
  have positive : 0 < d := by
    have quad : 8 * n + 4 ≤ 3 * n ^ 2 := by
      nlinarith [Nat.mul_le_mul_right n (show 5 ≤ n by omega)]
    dsimp [d]
    split <;> omega
  have allDist (σ : Perm (Fin n)) : S_oeis_a186144.dist n σ ≤ d := by
    apply dist_of_word
    apply mem_ball.mp
    change σ ∈ ball d
    rw [full]
    exact Finset.mem_univ _
  have earlier (σ : Perm (Fin n)) : σ ∈ ball (d - 1) ↔ S_oeis_a186144.dist n σ ≤ d - 1 := by
    constructor
    · exact fun h => dist_of_word (mem_ball.mp h)
    · intro h
      have inFull : σ ∈ ball d := by rw [full]; exact Finset.mem_univ _
      obtain ⟨w, _, gen, prod⟩ := mem_ball.mp inFull
      exact mem_ball.mpr (word_of_dist h ⟨w, gen, prod⟩)
  have nonempty : (Finset.univ \ ball (d - 1)).Nonempty := by
    apply Finset.card_pos.mp
    rw [counted]
    split <;> decide
  have diameter : diam n = d := by
    unfold diam
    apply le_antisymm
    · exact Finset.sup_le fun σ _ => allDist σ
    · obtain ⟨σ, hσ⟩ := nonempty
      have lower : ¬ S_oeis_a186144.dist n σ ≤ d - 1 :=
        fun le => (Finset.mem_sdiff.mp hσ).2 ((earlier σ).mpr le)
      have ds : d ≤ S_oeis_a186144.dist n σ := by omega
      exact ds.trans (Finset.le_sup (f := S_oeis_a186144.dist n) (Finset.mem_univ σ))
  unfold a
  have layer : Finset.univ.filter (fun σ : Perm (Fin n) => S_oeis_a186144.dist n σ = diam n) =
      Finset.univ \ ball (d - 1) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, diameter, earlier]
    have le := allDist σ
    omega
  rw [layer]
  exact counted

end OMA.R_oeis_a186144_R1
