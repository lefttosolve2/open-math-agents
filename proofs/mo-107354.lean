import OMAStatements.S_mo_107354
import Mathlib


namespace OMA.X_mo_107354
open PiNat
open Classical

abbrev Cn := ℕ → Bool

lemma exists_cyl {G : Set Cn} (hG : IsOpen G) {x : Cn} (hx : x ∈ G) :
    ∃ L, cylinder x L ⊆ G := by
  obtain ⟨s, ⟨y, n, rfl⟩, hxs, hsG⟩ :=
    (isTopologicalBasis_cylinders (fun _ : ℕ => Bool)).exists_subset_of_mem_open hx hG
  refine ⟨n, fun z hz => hsG ?_⟩
  rw [mem_cylinder_iff] at *
  intro i hi
  rw [hz i hi, hxs i hi]

lemma extend1 {G : Set Cn} (hG : IsOpen G) (hd : Dense G) (x : Cn) (L : ℕ) :
    ∃ y : Cn, ∃ L', L ≤ L' ∧ (∀ i < L, y i = x i) ∧ cylinder y L' ⊆ G := by
  obtain ⟨y, hyc, hyG⟩ := hd.inter_open_nonempty (cylinder x L)
    (isOpen_cylinder (fun _ : ℕ => Bool) x L) ⟨x, by simp [mem_cylinder_iff]⟩
  obtain ⟨L1, h1⟩ := exists_cyl hG hyG
  exact ⟨y, max L L1, le_max_left _ _, mem_cylinder_iff.1 hyc,
    (cylinder_anti y (le_max_right _ _)).trans h1⟩

lemma extendFin {G : Set Cn} (hG : IsOpen G) (hd : Dense G) (L : ℕ) (S : Finset Cn) :
    ∃ L', L < L' ∧ ∀ x ∈ S, ∃ y : Cn, (∀ i < L, y i = x i) ∧ cylinder y L' ⊆ G := by
  induction S using Finset.induction_on with
  | empty => exact ⟨L + 1, by omega, by simp⟩
  | insert a S _ ih =>
    obtain ⟨L0, hL0, h0⟩ := ih
    obtain ⟨y, L1, _, hy, h1⟩ := extend1 hG hd a L
    refine ⟨max L0 L1, lt_of_lt_of_le hL0 (le_max_left _ _), ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨y, hy, (cylinder_anti y (le_max_right _ _)).trans h1⟩
    · obtain ⟨y', hy', h'⟩ := h0 x hx
      exact ⟨y', hy', (cylinder_anti y' (le_max_left _ _)).trans h'⟩

def trunc (L : ℕ) (x : Cn) : Cn := fun i => if i < L then x i else false

lemma extendAll {G : Set Cn} (hG : IsOpen G) (hd : Dense G) (L : ℕ) :
    ∃ L', L < L' ∧ ∀ x : Cn, ∃ y : Cn, (∀ i < L, y i = x i) ∧ cylinder y L' ⊆ G := by
  have hfin : (Set.range (trunc L)).Finite := by
    refine (Set.finite_range (fun σ : Fin L → Bool =>
      (fun i => if h : i < L then σ ⟨i, h⟩ else false : Cn))).subset ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨fun i => x i, ?_⟩
    funext i
    by_cases h : i < L <;> simp [trunc, h]
  obtain ⟨L', hL', h⟩ := extendFin hG hd L hfin.toFinset
  refine ⟨L', hL', fun x => ?_⟩
  obtain ⟨y, hy, hc⟩ := h (trunc L x) (by simp)
  exact ⟨y, fun i hi => by rw [hy i hi]; simp [trunc, hi], hc⟩

noncomputable def wseq (p : ℕ → ℕ) (x : Set ℕ) (ch : ℕ → Cn → Cn) : ℕ → Cn
  | 0 => fun _ => false
  | n + 1 => if Set.Ico (p n) (p (n + 1)) ⊆ x then
      (fun i => if i < p (n + 1) then ch n (wseq p x ch n) i else false)
    else wseq p x ch n

section
variable (p : ℕ → ℕ) (x : Set ℕ) (ch : ℕ → Cn → Cn) (hp : StrictMono p)
  (hch : ∀ n w i, i < p n → ch n w i = w i)

include hp in
lemma wseq_zero : ∀ n i, p n ≤ i → wseq p x ch n i = false := by
  intro n
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    intro i hi
    have : p n < p (n + 1) := hp (by omega)
    simp only [wseq]
    split_ifs with h
    · simp; omega
    · exact ih i (by omega)

include hch in
lemma wseq_sub : ∀ n i, wseq p x ch n i = true → i ∈ x := by
  intro n
  induction n with
  | zero => intro i h; simp [wseq] at h
  | succ n ih =>
    intro i hi
    simp only [wseq] at hi
    split_ifs at hi with h
    · by_cases h1 : i < p (n + 1)
      · simp [h1] at hi
        by_cases h2 : i < p n
        · rw [hch n _ i h2] at hi; exact ih i hi
        · exact h ⟨by omega, h1⟩
      · simp [h1] at hi
    · exact ih i hi

include hp hch in
lemma wseq_step : ∀ n i, i < p n → wseq p x ch (n + 1) i = wseq p x ch n i := by
  intro n i hi
  have : p n < p (n + 1) := hp (by omega)
  simp only [wseq]
  split_ifs with h
  · simp [show i < p (n + 1) by omega, hch n _ i hi]
  · rfl

include hp hch in
lemma wseq_stable : ∀ m n, m ≤ n → ∀ i < p m, wseq p x ch n i = wseq p x ch m i := by
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => intro i _; rfl
  | succ n hmn ih =>
    intro i hi
    rw [wseq_step p x ch hp hch n i (lt_of_lt_of_le hi (hp.monotone hmn)), ih i hi]

include hp hch in
lemma lim_eq (n i : ℕ) (hi : i < p n) :
    wseq p x ch (i + 1) i = wseq p x ch n i := by
  have hle : i + 1 ≤ p (i + 1) := hp.le_apply
  rw [← wseq_stable p x ch hp hch (i + 1) (max n (i + 1)) (le_max_right _ _) i (by omega),
    wseq_stable p x ch hp hch n (max n (i + 1)) (le_max_left _ _) i hi]
end

theorem talagrand (P : Set ℕ → Prop) (hP : ∀ a b, a ⊆ b → P b → P a)
    (hM : IsMeagre {f : Cn | P {n | f n = true}}) :
    ∃ p : ℕ → ℕ, p 0 = 0 ∧ StrictMono p ∧ ∀ x : Set ℕ,
      (∀ M, ∃ m ≥ M, Set.Ico (p m) (p (m + 1)) ⊆ x) → ¬ P x := by
  obtain ⟨t, htM, htG, htd⟩ := mem_residual.1 hM
  obtain ⟨U, hUo, rfl⟩ := isGδ_iff_eq_iInter_nat.1 htG
  let G : ℕ → Set Cn := fun n => ⋂ k ∈ Finset.range (n + 1), U k
  have hGo : ∀ n, IsOpen (G n) := fun n => isOpen_biInter_finset (fun k _ => hUo k)
  have hGd : ∀ n, Dense (G n) := fun n => htd.mono
    (fun z hz => Set.mem_iInter₂.2 (fun k _ => Set.mem_iInter.1 hz k))
  have hstep : ∀ n L, ∃ L', L < L' ∧ ∀ x : Cn, ∃ y : Cn, (∀ i < L, y i = x i) ∧
      cylinder y L' ⊆ G n := fun n L => extendAll (hGo n) (hGd n) L
  choose st hst using hstep
  let p : ℕ → ℕ := fun n => Nat.rec 0 (fun k pk => st k pk) n
  have hp0 : p 0 = 0 := rfl
  have hpS : ∀ n, p (n + 1) = st n (p n) := fun n => rfl
  have hpm : StrictMono p := strictMono_nat_of_lt_succ (fun n => by rw [hpS]; exact (hst n (p n)).1)
  have hch0 : ∀ n (w : Cn), ∃ y : Cn, (∀ i < p n, y i = w i) ∧ cylinder y (p (n + 1)) ⊆ G n := by
    intro n w
    rw [hpS]
    exact (hst n (p n)).2 w
  choose ch hch1 hch2 using hch0
  refine ⟨p, hp0, hpm, fun x hx hPx => ?_⟩
  let z : Cn := fun i => wseq p x ch (i + 1) i
  have hzw : ∀ n i, i < p n → z i = wseq p x ch n i := fun n i hi =>
    lim_eq p x ch hpm hch1 n i hi
  have hzx : {n | z n = true} ⊆ x := fun i hi => wseq_sub p x ch hch1 (i + 1) i hi
  have hzG : ∀ n, Set.Ico (p n) (p (n + 1)) ⊆ x → z ∈ G n := by
    intro n hn
    apply hch2 n (wseq p x ch n)
    rw [mem_cylinder_iff]
    intro i hi
    rw [hzw (n + 1) i hi]
    simp only [wseq, if_pos hn, if_pos hi]
  have hzt : z ∈ ⋂ n, U n := by
    simp only [Set.mem_iInter]
    intro k
    obtain ⟨m, hm, hmx⟩ := hx k
    have := hzG m hmx
    simp only [G, Set.mem_iInter] at this
    exact this k (Finset.mem_range.2 (by omega))
  exact htM hzt (hP _ _ hzx hPx)

open OMA.S_mo_107354 in
theorem sol : ∀ (I : Order.Ideal (Set ℕ)) (J : ℕ → Order.Ideal (Set ℕ)),
    IsMeagreIdeal I → (∀ x, IsMeagreIdeal (J x)) →
    ∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 0 ∧ StrictMono p ∧ StrictMono q ∧
      ∀ A : Set (ℕ × ℕ),
        (∀ M : ℕ, ∃ m ≥ M, ∀ N : ℕ, ∃ n ≥ N, block p m ×ˢ block q n ⊆ A) →
        largeRows J A ∉ I := by
  intro I J hI hJ
  obtain ⟨p, hp0, hpm, hp⟩ := talagrand (fun s => s ∈ I) (fun a b hab hb => I.lower hab hb) hI
  obtain ⟨q, hq0, hqm, hq⟩ := talagrand (fun s => ∃ r, s ∈ J r)
    (fun a b hab ⟨r, hb⟩ => ⟨r, (J r).lower hab hb⟩) (by
      have : {f : Cn | ∃ r, {n | f n = true} ∈ J r} = ⋃ r, {f : Cn | {n | f n = true} ∈ J r} := by
        ext; simp
      rw [this]
      exact isMeagre_iUnion hJ)
  refine ⟨p, q, hp0, hq0, hpm, hqm, fun A hA => hp _ ?_⟩
  intro M
  obtain ⟨m, hm, hmA⟩ := hA M
  refine ⟨m, hm, fun r hr => ?_⟩
  show {y | (r, y) ∈ A} ∉ J r
  intro hmem
  apply hq {y | (r, y) ∈ A} _ ⟨r, hmem⟩
  intro N
  obtain ⟨n, hn, hsub⟩ := hmA N
  exact ⟨n, hn, fun y hy => hsub (Set.mk_mem_prod hr hy)⟩

end OMA.X_mo_107354

theorem OMA.solution : type_of% @OMA.S_mo_107354.main := OMA.X_mo_107354.sol
