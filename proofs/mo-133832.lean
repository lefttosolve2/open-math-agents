import OMAStatements.S_mo_133832
import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_133832

private theorem ladnerH_step (M : ComplexityModel) (n : Nat) :
    ladnerH M (n + 1) = ladnerH M n ∨ ladnerH M (n + 1) = ladnerH M n + 1 := by
  rw [ladnerH]
  split <;> split <;> first | exact Or.inr rfl | exact Or.inl rfl

private theorem ladnerH_mono (M : ComplexityModel) {a b : Nat} (h : a ≤ b) :
    ladnerH M a ≤ ladnerH M b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => change ladnerH M a ≤ ladnerH M (m + 1); rcases ladnerH_step M m with h1 | h1 <;> omega

private theorem iff_of_not_iff_not {P Q : Prop} (h : ¬ (P ↔ ¬ Q)) : P ↔ Q := by
  cases Classical.em P with
  | inl hp => cases Classical.em Q with
    | inl hq => exact ⟨fun _ => hq, fun _ => hp⟩
    | inr hnq => exact False.elim (h ⟨fun _ => hnq, fun _ => hp⟩)
  | inr hnp => cases Classical.em Q with
    | inl hq => exact False.elim (h ⟨fun hp => False.elim (hnp hp), fun hnq => False.elim (hnq hq)⟩)
    | inr hnq => exact ⟨fun hp => False.elim (hnp hp), fun hq => False.elim (hnq hq)⟩

private theorem ladnerH_not_stuck_even (M : ComplexityModel) (hPneNP : ¬ M.InP M.SAT)
    (i N : Nat) (h : ∀ n ≥ N, ladnerH M n = 2 * i) : False := by
  have heq : ∀ x, M.P_enum i x ↔ ladnerLang M x := fun x => by
    let n := max N (max x (M.size x))
    have hn : ladnerH M n = 2 * i := h n (Nat.le_max_left _ _)
    have hn1 : ladnerH M (n + 1) = 2 * i := h (n + 1) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _))
    rw [ladnerH] at hn1
    rw [hn, if_pos (show (2 * i) % 2 = 0 by omega), show (2 * i) / 2 = i by omega] at hn1
    have hnowit : ¬ (ladnerLang M x ↔ ¬ M.P_enum i x) := fun hwit => by
      have hex : ∃ x', x' < n + 1 ∧ ∃ _ : M.size x' ≤ n,
          (M.SAT x' ∧ ladnerH M (M.size x') % 2 = 0) ↔ ¬ M.P_enum i x' :=
        ⟨x, by omega, by omega, hwit⟩
      rw [if_pos hex] at hn1; omega
    exact (iff_of_not_iff_not hnowit).symm
  have hIinP : M.InP (ladnerLang M) := M.P_finite_diff (M.P_enum i) (ladnerLang M) 0 (M.P_enum_sound i) (fun x _ => heq x)
  have hSATinP : M.InP M.SAT := M.P_finite_diff (ladnerLang M) M.SAT N hIinP fun x hx => by
    unfold ladnerLang; rw [h (M.size x) hx]; simp [show (2 * i) % 2 = 0 by omega]
  exact hPneNP hSATinP

private theorem ladnerH_not_stuck_odd (M : ComplexityModel) (hPneNP : ¬ M.InP M.SAT)
    (i N : Nat) (h : ∀ n ≥ N, ladnerH M n = 2 * i + 1) : False := by
  have hred : ∀ x, M.SAT x ↔ ladnerLang M (M.R_enum i x) := fun x => by
    let n := max N (max x (M.size (M.R_enum i x)))
    have hn : ladnerH M n = 2 * i + 1 := h n (Nat.le_max_left _ _)
    have hn1 : ladnerH M (n + 1) = 2 * i + 1 := h (n + 1) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _))
    rw [ladnerH] at hn1
    rw [hn, if_neg (show ¬ (2 * i + 1) % 2 = 0 by omega), show (2 * i + 1) / 2 = i by omega] at hn1
    have hnowit : ¬ (M.SAT x ↔ ¬ ladnerLang M (M.R_enum i x)) := fun hwit => by
      have hex : ∃ x', x' < n + 1 ∧ ∃ _ : M.size (M.R_enum i x') ≤ n,
          M.SAT x' ↔ ¬ (M.SAT (M.R_enum i x') ∧ ladnerH M (M.size (M.R_enum i x')) % 2 = 0) :=
        ⟨x, by omega, by omega, hwit⟩
      rw [if_pos hex] at hn1; omega
    exact iff_of_not_iff_not hnowit
  have hIinP : M.InP (ladnerLang M) := M.P_finite_diff (fun _ => False) (ladnerLang M) N M.P_false fun x hx => by
    unfold ladnerLang; rw [h (M.size x) hx]; simp
  exact hPneNP (M.P_closed_red M.SAT (ladnerLang M) (M.R_enum i) (M.R_enum_sound i) hred hIinP)

private theorem ladnerH_unbounded (M : ComplexityModel) (hPneNP : ¬ M.InP M.SAT) :
    ∀ k : Nat, ∃ n, k ≤ ladnerH M n := by
  intro k; induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    rcases ih with ⟨N, hN⟩
    by_cases hgt : k + 1 ≤ ladnerH M N
    · exact ⟨N, hgt⟩
    · exact Classical.byContradiction fun hno => by
        have hall : ∀ n ≥ N, ladnerH M n = k := fun n hn => by
          have h1 : k ≤ ladnerH M n := Nat.le_trans hN (ladnerH_mono M hn)
          have h2 : ¬ (k + 1 ≤ ladnerH M n) := fun hge => hno ⟨n, hge⟩
          omega
        by_cases hev : k % 2 = 0
        · exact ladnerH_not_stuck_even M hPneNP (k / 2) N (fun n hn => by have := hall n hn; omega)
        · exact ladnerH_not_stuck_odd M hPneNP (k / 2) N (fun n hn => by have := hall n hn; omega)

private theorem ladnerH_transition (M : ComplexityModel) (k : Nat) :
    ∀ m, k + 1 ≤ ladnerH M m → ∃ n, ladnerH M n = k ∧ ladnerH M (n + 1) = k + 1 := by
  intro m; induction m with
  | zero => intro h; rw [ladnerH] at h; omega
  | succ m ih =>
    intro hm
    by_cases hprev : k + 1 ≤ ladnerH M m
    · exact ih hprev
    · rcases ladnerH_step M m with hs | hs
      · omega
      · exact ⟨m, by omega, by omega⟩

private theorem ladner_not_P (M : ComplexityModel) (hPneNP : ¬ M.InP M.SAT) : ¬ M.InP (ladnerLang M) := by
  intro hP
  rcases M.P_enum_complete (ladnerLang M) hP with ⟨i, hi⟩
  rcases ladnerH_unbounded M hPneNP (2 * i + 1) with ⟨m, hm⟩
  rcases ladnerH_transition M (2 * i) m hm with ⟨n, hn, hn1⟩
  rw [ladnerH] at hn1
  rw [hn, if_pos (show (2 * i) % 2 = 0 by omega), show (2 * i) / 2 = i by omega] at hn1
  by_cases hex : ∃ x, x < n + 1 ∧ ∃ _ : M.size x ≤ n,
      (M.SAT x ∧ ladnerH M (M.size x) % 2 = 0) ↔ ¬ M.P_enum i x
  · rcases hex with ⟨x, _, _, hwit⟩
    have hx := hi x
    cases Classical.em (M.P_enum i x) with
    | inl hq => exact (hwit.mp (hx.mpr hq)) hq
    | inr hnq => exact hnq (hx.mp (hwit.mpr hnq))
  · rw [if_neg hex] at hn1; omega

private theorem ladner_not_NPC (M : ComplexityModel) (hPneNP : ¬ M.InP M.SAT) : ¬ NPComplete M (ladnerLang M) := by
  intro ⟨_, hhard⟩
  rcases hhard M.SAT M.SAT_in_NP with ⟨f, hfP, hfred⟩
  rcases M.R_enum_complete f hfP with ⟨i, hi⟩
  rcases ladnerH_unbounded M hPneNP (2 * i + 2) with ⟨m, hm⟩
  rcases ladnerH_transition M (2 * i + 1) m hm with ⟨n, hn, hn1⟩
  rw [ladnerH] at hn1
  rw [hn, if_neg (show ¬ (2 * i + 1) % 2 = 0 by omega), show (2 * i + 1) / 2 = i by omega] at hn1
  by_cases hex : ∃ x, x < n + 1 ∧ ∃ _ : M.size (M.R_enum i x) ≤ n,
      M.SAT x ↔ ¬ (M.SAT (M.R_enum i x) ∧ ladnerH M (M.size (M.R_enum i x)) % 2 = 0)
  · rcases hex with ⟨x, _, _, hwit⟩
    have hx : M.SAT x ↔ ladnerLang M (M.R_enum i x) := by rw [← hi x]; exact hfred x
    cases Classical.em (M.SAT x) with
    | inl hs => exact (hwit.mp hs) (hx.mp hs)
    | inr hns => exact hns (hwit.mpr (fun hl => hns (hx.mpr hl)))
  · rw [if_neg hex] at hn1; omega

end OMA.S_mo_133832

open OMA.S_mo_133832 in
theorem OMA.solution : type_of% @OMA.S_mo_133832.main := by
  intro M hPneNP hLadNP
  have hNotP : ¬ M.InP (ladnerLang M) := ladner_not_P M hPneNP
  have hNotNPC : ¬ NPComplete M (ladnerLang M) := ladner_not_NPC M hPneNP
  refine ⟨⟨hLadNP, hNotP, hNotNPC⟩, fun W numW hW hWunary => ?_⟩
  let L := disjointUnion W (ladnerLang M)
  let numL := disjointNum numW
  have hL_npc : NPComplete M L := by
    refine ⟨M.NP_disjoint_union W (ladnerLang M) hW.1 hLadNP, fun B hB => ?_⟩
    rcases hW.2 B hB with ⟨f, hfP, hfred⟩
    refine ⟨fun x => 2 * f x, M.poly_comp _ _ M.poly_tag0 hfP, fun x => ?_⟩
    rw [hfred x]; simp [L, disjointUnion, show (2 * f x) % 2 = 0 by omega, show (2 * f x) / 2 = f x by omega]
  have hNotPseudo : ¬ M.InP (unaryOf M L numL) := fun hUinP => by
    apply hNotP
    refine M.P_closed_red (ladnerLang M) (unaryOf M L numL) (fun x => M.pair (2 * x + 1) 0) M.poly_tag1_unary (fun x => ?_) hUinP
    simp [unaryOf, L, numL, disjointUnion, disjointNum, M.unpair_pair, show (2 * x + 1) / 2 = x by omega]
  have hNotStrong : ¬ NPComplete M (unaryOf M L numL) := fun hUnpc => by
    have hy1 : ∃ y1, ladnerLang M y1 := Classical.byContradiction fun hno =>
      hNotP (M.P_finite_diff (fun _ => False) (ladnerLang M) 0 M.P_false fun x _ =>
        ⟨False.elim, fun hx => hno ⟨x, hx⟩⟩)
    have hy0 : ∃ y0, ¬ ladnerLang M y0 := Classical.byContradiction fun hno =>
      hNotP (M.P_finite_diff (fun _ => True) (ladnerLang M) 0 M.P_true fun x _ =>
        ⟨fun _ => Classical.byContradiction fun hnx => hno ⟨x, hnx⟩, fun _ => trivial⟩)
    rcases hy1 with ⟨y1, hLy1⟩; rcases hy0 with ⟨y0, hLy0⟩
    let g : Nat → Nat := fun u =>
      let z := (M.unpair u).1; let k := (M.unpair u).2
      if z % 2 = 0 then @ite _ (unaryOf M W numW (M.pair (z / 2) k)) (Classical.propDecidable _) y1 y0
      else if k = 0 then z / 2 else y0
    have hgP : M.IsPolyFn g := M.poly_unary_dispatch (unaryOf M W numW) y1 y0 hWunary
    have hgRed : ∀ u, unaryOf M L numL u ↔ ladnerLang M (g u) := fun u => by
      dsimp only [g, unaryOf, L, numL, disjointUnion, disjointNum]
      by_cases hz : (M.unpair u).1 % 2 = 0
      · simp only [hz, ite_true]
        by_cases hw : W ((M.unpair u).1 / 2) ∧ (M.unpair u).2 = numW ((M.unpair u).1 / 2)
        · simp [M.unpair_pair, hw, hLy1]
        · simp [M.unpair_pair, hw, hLy0]
      · simp only [hz, ite_false]
        by_cases hk : (M.unpair u).2 = 0
        · simp [hk]
        · simp [hk, hLy0]
    apply hNotNPC; refine ⟨hLadNP, fun B hB => ?_⟩
    rcases hUnpc.2 B hB with ⟨f, hfP, hfred⟩
    exact ⟨fun x => g (f x), M.poly_comp g f hgP hfP, fun x => (hfred x).trans (hgRed (f x))⟩
  exact ⟨hL_npc, hNotPseudo, hNotStrong⟩
