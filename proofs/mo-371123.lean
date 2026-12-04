import OMAStatements.S_mo_371123
import Mathlib

namespace OMA371123

open OMA.S_mo_371123 Set

noncomputable def qs (A : Strategy) (g : Input) : ℕ → Transcript → List Query
  | 0, _ => []
  | n + 1, tr => match A tr with
    | .inl q => q :: qs A g n ((q, response g q) :: tr)
    | .inr _ => []

def qpt : Query → I
  | .forward x => x
  | .inverse y => y

theorem run_congr (A : Strategy) (g g' : Input) : ∀ (n : ℕ) (tr : Transcript),
    (∀ q ∈ qs A g n tr, response g' q = response g q) → run A g' n tr = run A g n tr
  | 0, tr, _ => by simp only [run]
  | n + 1, tr, h => by
    simp only [run]
    simp only [qs] at h
    cases hA : A tr with
    | inl q =>
      rw [hA] at h
      simp only [List.mem_cons, forall_eq_or_imp] at h
      simp only
      rw [h.1]
      exact run_congr A g g' n _ h.2
    | inr out => rfl

theorem run_det (A : Strategy) (g : Input) : ∀ (n m : ℕ) (tr : Transcript) (o o' : Option I),
    run A g n tr = some o → run A g m tr = some o' → o = o'
  | 0, 0, tr, o, o', h1, h2 => by
    simp only [run] at h1 h2
    cases hA : A tr with
    | inl q => rw [hA] at h1; simp at h1
    | inr out => rw [hA] at h1 h2; simp at h1 h2; rw [← h1, ← h2]
  | 0, m + 1, tr, o, o', h1, h2 => by
    simp only [run] at h1 h2
    cases hA : A tr with
    | inl q => rw [hA] at h1; simp at h1
    | inr out => rw [hA] at h1 h2; simp at h1 h2; rw [← h1, ← h2]
  | n + 1, 0, tr, o, o', h1, h2 => by
    simp only [run] at h1 h2
    cases hA : A tr with
    | inl q => rw [hA] at h2; simp at h2
    | inr out => rw [hA] at h1 h2; simp at h1 h2; rw [← h1, ← h2]
  | n + 1, m + 1, tr, o, o', h1, h2 => by
    simp only [run] at h1 h2
    cases hA : A tr with
    | inl q => rw [hA] at h1 h2; exact run_det A g n m _ o o' h1 h2
    | inr out => rw [hA] at h1 h2; simp at h1 h2; rw [← h1, ← h2]

theorem response_inv (g : Input) (y : I) (hy : g.eval y = y) :
    response g (.inverse y) = some y := by
  have hex : ∃ x, g.eval x = y := ⟨y, hy⟩
  simp only [response]
  rw [dif_pos hex]
  congr 1
  exact g.increasing.injective ((Classical.choose_spec hex).trans hy.symm)

theorem response_eq (g g' : Input) (q : Query) (h : g.eval (qpt q) = qpt q)
    (h' : g'.eval (qpt q) = qpt q) : response g' q = response g q := by
  cases q with
  | forward x =>
    simp only [qpt] at h h'
    simp only [response, h, h']
  | inverse y =>
    simp only [qpt] at h h'
    rw [response_inv g y h, response_inv g' y h']

def idInput : Input := ⟨id, continuous_id, strictMono_id⟩

noncomputable def bf (p δ : ℝ) (y : ℝ) : ℝ := y - max 0 (δ - |y - p|) / 2

theorem bf_mem (p δ : ℝ) (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (y : I) :
    bf p δ y ∈ I := by
  obtain ⟨y, hy0, hy1⟩ := y
  simp only [bf]
  constructor
  · rcases le_total (δ - |y - p|) 0 with h | h
    · rw [max_eq_left h]; simpa using hy0
    · rw [max_eq_right h]
      have := neg_abs_le (y - p)
      linarith
  · have : 0 ≤ max 0 (δ - |y - p|) := le_max_left _ _
    linarith

theorem bf_lip (p δ y z : ℝ) :
    |max 0 (δ - |y - p|) - max 0 (δ - |z - p|)| ≤ |y - z| := by
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show δ - |y - p| - (δ - |z - p|) = |z - p| - |y - p| by ring]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [show z - p - (y - p) = z - y by ring, abs_sub_comm]

theorem bf_strictMono (p δ : ℝ) : StrictMono (bf p δ) := by
  intro y z hyz
  have h := bf_lip p δ y z
  rw [abs_sub_comm y z, abs_of_pos (sub_pos.2 hyz)] at h
  have h2 := (abs_le.1 h).1
  simp only [bf]
  linarith

noncomputable def bump (p δ : ℝ) (hp : 1 / 2 < p) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) : Input where
  eval y := ⟨bf p δ y, bf_mem p δ hp hδ hδ' y⟩
  continuous_eval := by
    apply Continuous.subtype_mk
    simp only [bf]
    fun_prop
  increasing := by
    intro y z hyz
    exact bf_strictMono p δ hyz

theorem bf_far (p δ y : ℝ) (h : δ ≤ |y - p|) : bf p δ y = y := by
  simp only [bf]
  rw [max_eq_left (by linarith)]
  ring

theorem disproof_aux : ¬ (∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
    ∃ A : Strategy, ∀ g : Input, ∃ n out, run A g n [] = some out ∧ Correct g s t out) := by
  intro h
  obtain ⟨A, hA⟩ := h (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨n, out, hrun, hcor⟩ := hA idInput
  have hout : out = none := by
    cases out with
    | none => rfl
    | some x =>
      exfalso
      obtain ⟨hx, hlt⟩ := hcor
      simp [idInput] at hlt
  subst hout
  let F : Finset ℝ := ((qs A idInput n []).map (fun q => ((qpt q : I) : ℝ))).toFinset
  obtain ⟨p, hpI, hpF⟩ := (Set.Ioo_infinite (by norm_num : (1 / 2 : ℝ) < 1)).exists_notMem_finset F
  have hopen : IsOpen ((F : Set ℝ)ᶜ) := F.finite_toSet.isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen p hpF
  set δ := min ε (1 / 4) with hδdef
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδ' : δ ≤ 1 / 4 := min_le_right _ _
  have hδε : δ ≤ ε := min_le_left _ _
  let g' := bump p δ hpI.1 hδ hδ'
  have hfar : ∀ r ∈ F, δ ≤ |r - p| := by
    intro r hr
    by_contra hlt
    push Not at hlt
    have : r ∈ Metric.ball p ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      linarith
    exact hball this hr
  have hcongr : run A g' n [] = run A idInput n [] := by
    apply run_congr
    intro q hq
    apply response_eq
    · rfl
    · apply Subtype.ext
      show bf p δ (qpt q) = qpt q
      apply bf_far
      apply hfar
      simp only [F, List.mem_toFinset, List.mem_map]
      exact ⟨q, hq, rfl⟩
  obtain ⟨n', out', hrun', hcor'⟩ := hA g'
  have heq : out' = none := run_det A g' n' n [] out' none hrun' (hcongr.trans hrun)
  subst heq
  have hx : p - 1 / 2 ∈ I := ⟨by linarith [hpI.1], by linarith [hpI.2]⟩
  apply hcor' ⟨p - 1 / 2, hx⟩
  have hx2 : ((⟨p - 1 / 2, hx⟩ : I) : ℝ) + 1 / 2 ∈ I := by
    simp only
    exact ⟨by linarith [hpI.1], by linarith [hpI.2]⟩
  refine ⟨hx2, ?_⟩
  show bf p δ (p - 1 / 2 + 1 / 2) - bf p δ (p - 1 / 2) < 1 / 2
  rw [bf_far p δ (p - 1 / 2) (by rw [show p - 1 / 2 - p = -(1 / 2) by ring, abs_neg, abs_of_pos (by norm_num)]; linarith)]
  simp only [bf, show p - 1 / 2 + 1 / 2 - p = 0 by ring, abs_zero, sub_zero, max_eq_right hδ.le]
  linarith

end OMA371123


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371123.main) := OMA371123.disproof_aux
