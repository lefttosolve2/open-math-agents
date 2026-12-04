import OMAStatements.S_arxiv_1908_02259

namespace OMA.X_arxiv_1908_02259
open OMA.S_arxiv_1908_02259

def R1 (a b : ℕ) : Prop := b = a + 1 ∨ a = b + 1
def R2 (a b : ℕ) : Prop := b ≤ a + 1

lemma up_up (a : ℕ) (t : List ℕ) : upHeights (a :: (a+1) :: t) = (a+1) :: upHeights ((a+1) :: t) := by
  simp [upHeights]

lemma up_down (b : ℕ) (t : List ℕ) : upHeights ((b+1) :: b :: t) = upHeights (b :: t) := by
  simp [upHeights, show b ≠ b + 1 + 1 by omega]

theorem count_len : ∀ (S : List ℕ) (a e : ℕ), List.IsChain R1 (a :: S) → (a :: S).getLast? = some e →
    2 * (upHeights (a :: S)).length + a = S.length + e
  | [], a, e, _, he => by simp at he; simp [upHeights, he]
  | b :: t, a, e, hc, he => by
    rw [List.isChain_cons_cons] at hc
    have he' : (b :: t).getLast? = some e := by
      rw [List.getLast?_cons_cons] at he; exact he
    have ih := count_len t b e hc.2 he'
    rcases hc.1 with h | h
    · subst h; rw [up_up]; simp only [List.length_cons] at ih ⊢; omega
    · subst h; rw [up_down]; simp only [List.length_cons] at ih ⊢; omega

theorem pos_up : ∀ (l : List ℕ), ∀ x ∈ upHeights l, 0 < x
  | [] => by simp [upHeights]
  | [_] => by simp [upHeights]
  | a :: b :: t => by
    intro x hx
    simp only [upHeights] at hx
    split_ifs at hx with h
    · rcases List.mem_cons.1 hx with h' | h'
      · omega
      · exact pos_up (b :: t) x h'
    · exact pos_up (b :: t) x hx

lemma mono2 {a b : ℕ} {l : List ℕ} (h : List.IsChain R2 (b :: l)) (hab : b ≤ a) :
    List.IsChain R2 (a :: l) := by
  cases l with
  | nil => exact List.isChain_singleton _
  | cons c l' =>
    rw [List.isChain_cons_cons] at h ⊢
    exact ⟨by unfold R2 at h ⊢; omega, h.2⟩

theorem chain_up : ∀ (S : List ℕ) (a : ℕ), List.IsChain R1 (a :: S) →
    List.IsChain R2 (a :: upHeights (a :: S))
  | [], a, _ => by simp [upHeights]
  | b :: t, a, hc => by
    rw [List.isChain_cons_cons] at hc
    have ih := chain_up t b hc.2
    rcases hc.1 with h | h
    · subst h; rw [up_up, List.isChain_cons_cons]
      exact ⟨le_refl _, ih⟩
    · subst h; rw [up_down]
      exact mono2 ih (Nat.le_succ b)

theorem inj_up : ∀ (S S' : List ℕ) (a : ℕ), List.IsChain R1 (a :: S) → List.IsChain R1 (a :: S') →
    S.length = S'.length → upHeights (a :: S) = upHeights (a :: S') → S = S'
  | [], S', _, _, _, hl, _ => by simp at hl; exact (List.length_eq_zero_iff.1 hl.symm).symm
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | b :: t, b' :: t', a, hc, hc', hl, hu => by
    have hc0 := hc
    have hc0' := hc'
    rw [List.isChain_cons_cons] at hc hc'
    simp only [List.length_cons, add_left_inj] at hl
    have hd1 := chain_up t' b' hc'.2
    have hd2 := chain_up t b hc.2
    rcases hc.1 with h | h <;> rcases hc'.1 with h' | h'
    · subst h; subst h'
      rw [up_up, up_up] at hu
      rw [inj_up t t' (a+1) hc.2 hc'.2 hl (List.cons.inj hu).2]
    · exfalso
      subst h; subst h'
      rw [up_up, up_down] at hu
      rw [← hu, List.isChain_cons_cons] at hd1
      unfold R2 at hd1; omega
    · exfalso
      subst h; subst h'
      rw [up_up, up_down] at hu
      rw [hu, List.isChain_cons_cons] at hd2
      unfold R2 at hd2; omega
    · subst h
      have hbb : b = b' := by omega
      subst hbb
      rw [up_down, up_down] at hu
      rw [inj_up t t' b hc.2 hc'.2 hl hu]

def downTo : ℕ → List ℕ
  | 0 => [0]
  | c + 1 => (c + 1) :: downTo c

lemma downTo_cons (c : ℕ) : ∃ r, downTo c = c :: r := by
  cases c <;> simp [downTo]

lemma downTo_chain : ∀ c, List.IsChain R1 (downTo c)
  | 0 => List.isChain_singleton _
  | c + 1 => by
    obtain ⟨r, hr⟩ := downTo_cons c
    have := downTo_chain c
    rw [downTo, hr, List.isChain_cons_cons]
    rw [hr] at this
    exact ⟨Or.inr rfl, this⟩

lemma downTo_last : ∀ c, (downTo c).getLast? = some 0
  | 0 => rfl
  | c + 1 => by
    obtain ⟨r, hr⟩ := downTo_cons c
    have := downTo_last c
    rw [downTo, hr, List.getLast?_cons_cons, ← hr, this]

lemma downTo_up : ∀ c, upHeights (downTo c) = []
  | 0 => rfl
  | c + 1 => by
    obtain ⟨r, hr⟩ := downTo_cons c
    have := downTo_up c
    rw [downTo, hr, up_down, ← hr, this]

def build : ℕ → List ℕ → List ℕ
  | c, [] => downTo c
  | c, h :: hs =>
    if h = c + 1 then c :: build (c + 1) hs
    else
      match c with
      | 0 => [0]
      | c' + 1 => (c' + 1) :: build c' (h :: hs)
termination_by c hs => (hs.length, c)


lemma build_cons (c : ℕ) (hs : List ℕ) : ∃ r, build c hs = c :: r := by
  cases hs with
  | nil => rw [build]; exact downTo_cons c
  | cons h hs =>
    rw [build.eq_def]
    dsimp only
    split_ifs
    · exact ⟨_, rfl⟩
    · cases c with
      | zero => exact ⟨[], rfl⟩
      | succ c' => exact ⟨_, rfl⟩

lemma build_nil (c : ℕ) : build c [] = downTo c := by rw [build]

lemma build_up (c h : ℕ) (hs : List ℕ) (hh : h = c + 1) : build c (h :: hs) = c :: build (c+1) hs := by
  rw [build.eq_def]; dsimp only; rw [if_pos hh]

lemma build_down (c h : ℕ) (hs : List ℕ) (hh : ¬ h = c + 1 + 1) :
    build (c+1) (h :: hs) = (c+1) :: build c (h :: hs) := by
  rw [build.eq_def]; dsimp only; rw [if_neg hh]

def Valid (c : ℕ) (hs : List ℕ) : Prop := List.IsChain R2 (c :: hs) ∧ ∀ x ∈ hs, 0 < x

theorem build_spec : ∀ (c : ℕ) (hs : List ℕ), Valid c hs →
    List.IsChain R1 (build c hs) ∧ (build c hs).getLast? = some 0 ∧ upHeights (build c hs) = hs
  | c, [], _ => by rw [build_nil]; exact ⟨downTo_chain c, downTo_last c, downTo_up c⟩
  | c, h :: hs, hv => by
    obtain ⟨hv1, hv2⟩ := hv
    rw [List.isChain_cons_cons] at hv1
    by_cases hh : h = c + 1
    · have hv' : Valid (c+1) hs := by
        refine ⟨?_, fun x hx => hv2 x (List.mem_cons_of_mem _ hx)⟩
        rw [← hh]; exact hv1.2
      obtain ⟨ch, la, up⟩ := build_spec (c+1) hs hv'
      obtain ⟨r, hr⟩ := build_cons (c+1) hs
      rw [build_up c h hs hh]
      rw [hr] at ch la up ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [List.isChain_cons_cons]; exact ⟨Or.inl rfl, ch⟩
      · rw [List.getLast?_cons_cons]; exact la
      · rw [up_up, up, hh]
    · have hpos : 0 < h := hv2 h List.mem_cons_self
      have hle : h ≤ c + 1 := hv1.1
      cases c with
      | zero => exfalso; omega
      | succ c' =>
        have hv' : Valid c' (h :: hs) := by
          refine ⟨?_, hv2⟩
          rw [List.isChain_cons_cons]
          refine ⟨?_, hv1.2⟩
          unfold R2; omega
        obtain ⟨ch, la, up⟩ := build_spec c' (h :: hs) hv'
        obtain ⟨r, hr⟩ := build_cons c' (h :: hs)
        rw [build_down c' h hs hh]
        rw [hr] at ch la up ⊢
        refine ⟨?_, ?_, ?_⟩
        · rw [List.isChain_cons_cons]; exact ⟨Or.inr rfl, ch⟩
        · rw [List.getLast?_cons_cons]; exact la
        · rw [up_down, up]
termination_by c hs => (hs.length, c)

theorem main' : ∀ n : ℕ, Set.BijOn (fun S => 0 :: upHeights S) (Dyck n) (HSet n) := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · rintro S ⟨hl, hh, he, hc⟩
    cases S with
    | nil => simp at hh
    | cons a S0 =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      have hcnt := count_len S0 0 0 hc he
      simp only [List.length_cons] at hl
      refine ⟨?_, rfl, chain_up S0 0 hc, fun x hx => pos_up _ x hx⟩
      simp only [List.length_cons]; omega
  · rintro S ⟨hl, hh, he, hc⟩ S' ⟨hl', hh', he', hc'⟩ hu
    cases S with
    | nil => simp at hh
    | cons a S0 =>
    cases S' with
    | nil => simp at hh'
    | cons a' S0' =>
      simp only [List.head?_cons, Option.some.injEq] at hh hh'
      subst hh; subst hh'
      simp only [List.length_cons] at hl hl'
      simp only [List.cons.injEq, true_and] at hu
      rw [inj_up S0 S0' 0 hc hc' (by omega) hu]
  · rintro H ⟨hl, hh, hc, hp⟩
    cases H with
    | nil => simp at hh
    | cons a hs =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      simp only [List.tail_cons] at hp
      obtain ⟨ch, la, up⟩ := build_spec 0 hs ⟨hc, hp⟩
      obtain ⟨r, hr⟩ := build_cons 0 hs
      refine ⟨build 0 hs, ⟨?_, ?_, la, ch⟩, ?_⟩
      · rw [hr] at ch la up ⊢
        have hcnt := count_len r 0 0 ch la
        rw [up] at hcnt
        simp only [List.length_cons] at hl ⊢
        omega
      · rw [hr]; rfl
      · show 0 :: upHeights (build 0 hs) = 0 :: hs
        rw [up]

end OMA.X_arxiv_1908_02259

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_02259.main := by
  exact OMA.X_arxiv_1908_02259.main'
