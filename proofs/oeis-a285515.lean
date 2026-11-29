import OMAStatements.S_oeis_a285515

/-!
Proof of `OMA.S_oeis_a285515.main`:
Factor `phi` as `dbl ∘ halfPhi`, where `halfPhi` sends `0 ↦ [1]`, `1 ↦ [0, 1]` and `dbl`
doubles each binary symbol (`0 ↦ [0, 0]`, `1 ↦ [1, 1]`). Then `tr (dbl u) = u` on binary
lists, giving `tr (phi w) = halfPhi w`, while `halfPhi (phi w) = psi (halfPhi w)` by direct
structural induction. Consequently, for every `i ≥ 1`,
`tr (phiIter (2 * i + 2)) = L` and `psiIter (2 * i + 2) = L ++ L` with
`L = psi^[2 * i + 1] [1]`, and since `2 * i + 1 < L.length`, indexing at `i - 1` agrees.
-/

namespace OMA.OeisA285515

open OMA.S_oeis_a285515

private def halfPhi : List ℕ → List ℕ
  | [] => []
  | 0 :: t => 1 :: halfPhi t
  | _ :: t => 0 :: 1 :: halfPhi t

private def dbl : List ℕ → List ℕ
  | [] => []
  | 0 :: t => 0 :: 0 :: dbl t
  | _ :: t => 1 :: 1 :: dbl t

private lemma halfPhi_bin (w : List ℕ) : ∀ x ∈ halfPhi w, x = 0 ∨ x = 1 := by
  induction w with
  | nil => simp [halfPhi]
  | cons a t ih =>
    cases a with
    | zero =>
      intro x hx
      simp only [halfPhi, List.mem_cons] at hx
      rcases hx with rfl | hx
      · right; rfl
      · exact ih x hx
    | succ a =>
      intro x hx
      simp only [halfPhi, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · left; rfl
      · right; rfl
      · exact ih x hx

private lemma phi_eq_dbl_halfPhi (w : List ℕ) : phi w = dbl (halfPhi w) := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | zero => simp [phi, halfPhi, dbl, ih]
    | succ a => simp [phi, halfPhi, dbl, ih]

private lemma tr_dbl (u : List ℕ) (hu : ∀ x ∈ u, x = 0 ∨ x = 1) : tr (dbl u) = u := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    have ha := hu a (by simp)
    have ht : ∀ x ∈ t, x = 0 ∨ x = 1 := fun x hx => hu x (by simp [hx])
    rcases ha with rfl | rfl
    · simp [dbl, tr, ih ht]
    · simp [dbl, tr, ih ht]

private lemma tr_phi (w : List ℕ) : tr (phi w) = halfPhi w := by
  rw [phi_eq_dbl_halfPhi]
  exact tr_dbl (halfPhi w) (halfPhi_bin w)

private lemma halfPhi_phi (w : List ℕ) : halfPhi (phi w) = psi (halfPhi w) := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | zero => simp [phi, halfPhi, psi, ih]
    | succ a => simp [phi, halfPhi, psi, ih]

private lemma halfPhi_phi_iter (k : ℕ) (w : List ℕ) :
    halfPhi (phi^[k] w) = psi^[k] (halfPhi w) := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (phi w), halfPhi_phi]

private lemma psi_append (u v : List ℕ) : psi (u ++ v) = psi u ++ psi v := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | zero => simp [psi, ih]
    | succ a => simp [psi, ih]

private lemma psi_iter_append (k : ℕ) (u v : List ℕ) :
    psi^[k] (u ++ v) = psi^[k] u ++ psi^[k] v := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, psi_append, ih]

private lemma two_mul_le_psi_length (w : List ℕ) : 2 * w.length ≤ (psi w).length := by
  induction w with
  | nil => simp [psi]
  | cons a t ih =>
    cases a with
    | zero => simp [psi]; omega
    | succ a => simp [psi]; omega

private lemma add_le_psi_iter_length (k : ℕ) (u : List ℕ) (hu : 1 ≤ u.length) :
    k + u.length ≤ (psi^[k] u).length := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hstep := two_mul_le_psi_length u
    have hnext := ih (psi u) (by omega)
    omega

end OMA.OeisA285515

theorem OMA.solution : type_of% @OMA.S_oeis_a285515.main := by
  intro i _hi
  unfold OMA.S_oeis_a285515.A285515 OMA.S_oeis_a285515.limPsi
  unfold OMA.S_oeis_a285515.phiIter OMA.S_oeis_a285515.psiIter
  have hphi :
      OMA.S_oeis_a285515.tr (OMA.S_oeis_a285515.phi^[2 * i + 2] [0]) =
        OMA.S_oeis_a285515.psi^[2 * i + 1] [1] := by
    rw [Function.iterate_succ_apply', OMA.OeisA285515.tr_phi,
      OMA.OeisA285515.halfPhi_phi_iter]
    rfl
  have hpsi :
      OMA.S_oeis_a285515.psi^[2 * i + 2] [0] =
        OMA.S_oeis_a285515.psi^[2 * i + 1] [1] ++ OMA.S_oeis_a285515.psi^[2 * i + 1] [1] := by
    rw [Function.iterate_succ_apply]
    have h0 : OMA.S_oeis_a285515.psi [0] = [1] ++ [1] := rfl
    rw [h0, OMA.OeisA285515.psi_iter_append]
  rw [hphi, hpsi]
  set L := OMA.S_oeis_a285515.psi^[2 * i + 1] [1]
  have hlen : (2 * i + 1) + ([1] : List ℕ).length ≤ L.length :=
    OMA.OeisA285515.add_le_psi_iter_length (2 * i + 1) [1] (by simp)
  have hidx : i - 1 < L.length := by omega
  have hidx2 : i - 1 < (L ++ L).length := by rw [List.length_append]; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hidx2, List.getElem?_eq_getElem hidx,
    List.getElem_append_left hidx]
