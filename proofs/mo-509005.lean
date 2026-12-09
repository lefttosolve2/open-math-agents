import OMAStatements.S_mo_509005

namespace OMA.P_mo_509005
open OMA.S_mo_509005

private theorem schlafli_classification (p q V E F : Nat)
    (hp : 3 ≤ p) (hq : 3 ≤ q) (_hE : 1 ≤ E)
    (hEuler : V + F = E + 2) (hF : p * F = 2 * E) (hV : q * V = 2 * E) :
    IsPlatonicSchlafli p q ∧ (p = 3 → q = 5 → V = 12 ∧ E = 30 ∧ F = 20) := by
  have hmul : p * (q * V) + q * (p * F) = p * q * (E + 2) := by
    have h1 : p * q * (V + F) = p * q * (E + 2) := congrArg (fun x => p * q * x) hEuler
    rw [Nat.mul_add] at h1
    have hv1 : p * q * V = p * (q * V) := Nat.mul_assoc p q V
    have hf1 : p * q * F = q * (p * F) := by
      rw [Nat.mul_comm p q, Nat.mul_assoc q p F]
    rw [hv1, hf1] at h1
    exact h1
  rw [hV, hF] at hmul
  have hlt : p * q < 2 * p + 2 * q := by
    by_contra hge
    have hge' : 2 * p + 2 * q ≤ p * q := Nat.le_of_not_lt hge
    have h1 : (2 * p + 2 * q) * E ≤ p * q * E := Nat.mul_le_mul_right E hge'
    have h2 : p * (2 * E) + q * (2 * E) = (2 * p + 2 * q) * E := by
      rw [Nat.add_mul, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm p 2, Nat.mul_comm q 2]
    have h3 : p * q * (E + 2) = p * q * E + 2 * (p * q) := by
      rw [Nat.mul_add, Nat.mul_comm (p * q) 2]
    have hpq : 1 ≤ p * q := Nat.mul_pos (by omega) (by omega)
    omega
  have hprod : (p - 2) * (q - 2) < 4 := by
    have heq : (p - 2) * (q - 2) + (2 * p + 2 * q) = p * q + 4 := by
      have hp2 : p = (p - 2) + 2 := by omega
      have hq2 : q = (q - 2) + 2 := by omega
      generalize p - 2 = a at hp2 ⊢
      generalize q - 2 = b at hq2 ⊢
      subst hp2; subst hq2
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_comm a 2]
      omega
    omega
  have hp_le : p ≤ 5 := by
    by_contra h
    have : 4 ≤ p - 2 := by omega
    have : 1 ≤ q - 2 := by omega
    have : 4 * 1 ≤ (p - 2) * (q - 2) := Nat.mul_le_mul ‹4 ≤ p - 2› ‹1 ≤ q - 2›
    omega
  have hq_le : q ≤ 5 := by
    by_contra h
    have : 1 ≤ p - 2 := by omega
    have : 4 ≤ q - 2 := by omega
    have : 1 * 4 ≤ (p - 2) * (q - 2) := Nat.mul_le_mul ‹1 ≤ p - 2› ‹4 ≤ q - 2›
    omega
  have hplat : IsPlatonicSchlafli p q := by
    unfold IsPlatonicSchlafli
    have hp_cases : p = 3 ∨ p = 4 ∨ p = 5 := by omega
    have hq_cases : q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hp_cases with rfl | rfl | rfl <;> rcases hq_cases with rfl | rfl | rfl <;> simp_all
  refine ⟨hplat, fun hp3 hq5 => ?_⟩
  subst hp3; subst hq5
  omega

private theorem stripZeros_len_le : ∀ L : List Sign, (stripZeros L).length ≤ L.length
  | [] => Nat.le_refl 0
  | .zero :: xs => Nat.le_trans (stripZeros_len_le xs) (Nat.le_succ _)
  | .pos :: xs => Nat.succ_le_succ (stripZeros_len_le xs)
  | .neg :: xs => Nat.succ_le_succ (stripZeros_len_le xs)

private theorem stripZeros_no_zero : ∀ (L : List Sign) (s : Sign), s ∈ stripZeros L → s ≠ .zero
  | [], _, h => nomatch h
  | .zero :: xs, s, h => stripZeros_no_zero xs s h
  | .pos :: xs, s, h => by
    simp only [stripZeros, List.mem_cons] at h
    rcases h with rfl | hmem
    · decide
    · exact stripZeros_no_zero xs s hmem
  | .neg :: xs, s, h => by
    simp only [stripZeros, List.mem_cons] at h
    rcases h with rfl | hmem
    · decide
    · exact stripZeros_no_zero xs s hmem

private theorem linChanges_le_len : ∀ (x : Sign) (xs : List Sign), linChanges (x :: xs) ≤ xs.length
  | _, [] => Nat.le_refl 0
  | x, y :: ys => by
    dsimp [linChanges]
    have ih := linChanges_le_len y ys
    by_cases h : x = y <;> simp only [h, ↓reduceIte] <;> omega

private theorem linChanges_parity :
    ∀ (x : Sign) (xs : List Sign),
      (∀ s ∈ x :: xs, s ≠ .zero) →
      linChanges (x :: xs) % 2 =
        if x = (x :: xs).getLast (List.cons_ne_nil x xs) then 0 else 1
  | x, [], _ => by simp [linChanges]
  | x, y :: ys, hnz => by
    have hx : x ≠ .zero := hnz x (List.mem_cons_self ..)
    have hy_all : ∀ s ∈ y :: ys, s ≠ .zero := fun s hs => hnz s (List.mem_cons_of_mem x hs)
    have hy : y ≠ .zero := hy_all y (List.mem_cons_self ..)
    have hlast_mem : (y :: ys).getLast (List.cons_ne_nil y ys) ∈ y :: ys :=
      List.getLast_mem (List.cons_ne_nil y ys)
    have hlast : (y :: ys).getLast (List.cons_ne_nil y ys) ≠ .zero := hy_all _ hlast_mem
    have ih := linChanges_parity y ys hy_all
    have hgl : (x :: y :: ys).getLast (List.cons_ne_nil x (y :: ys)) =
        (y :: ys).getLast (List.cons_ne_nil y ys) := rfl
    rw [hgl]
    dsimp [linChanges]
    generalize (y :: ys).getLast (List.cons_ne_nil y ys) = z at hlast ih ⊢
    cases x <;> cases y <;> cases z <;> simp_all <;> omega

private theorem cyclicChanges_even (L : List Sign) : cyclicChanges L % 2 = 0 := by
  unfold cyclicChanges
  cases h : stripZeros L with
  | nil => rfl
  | cons x xs =>
    have hnz : ∀ s ∈ x :: xs, s ≠ .zero := fun s hs =>
      stripZeros_no_zero L s (h ▸ hs)
    have hp := linChanges_parity x xs hnz
    dsimp only
    by_cases heq : x = (x :: xs).getLast (List.cons_ne_nil x xs)
    · rw [if_pos heq] at hp ⊢; omega
    · rw [if_neg heq] at hp ⊢; omega

private theorem cyclicChanges_le_len (L : List Sign) : cyclicChanges L ≤ L.length := by
  have hlen := stripZeros_len_le L
  unfold cyclicChanges
  cases h : stripZeros L with
  | nil => exact Nat.zero_le _
  | cons x xs =>
    rw [h] at hlen
    dsimp [List.length] at hlen
    have hlin := linChanges_le_len x xs
    dsimp only
    by_cases heq : x = (x :: xs).getLast (List.cons_ne_nil x xs)
    · rw [if_pos heq]; omega
    · rw [if_neg heq]; omega

private theorem cyclicChanges_le_two_of_le_three (L : List Sign) (h : L.length ≤ 3) :
    cyclicChanges L ≤ 2 := by
  have hle := cyclicChanges_le_len L
  have hev := cyclicChanges_even L
  omega

private theorem cyclicChanges_le_face_bound (L : List Sign) (h : 3 ≤ L.length) :
    cyclicChanges L ≤ 2 * (L.length - 2) := by
  have hle := cyclicChanges_le_len L
  have hev := cyclicChanges_even L
  omega

private theorem sumFin_le_sumFin :
    ∀ (n : Nat) (f g : Fin n → Nat), (∀ i, f i ≤ g i) → sumFin n f ≤ sumFin n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, h => by
    dsimp [sumFin]
    exact Nat.add_le_add (h ⟨0, Nat.zero_lt_succ n⟩)
      (sumFin_le_sumFin n (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ))

private theorem sumFin_const : ∀ (n c : Nat), sumFin n (fun _ => c) = n * c
  | 0, c => (Nat.zero_mul c).symm
  | n + 1, c => by
    dsimp [sumFin]
    rw [sumFin_const n c, Nat.succ_mul, Nat.add_comm]

private theorem sumFin_face_bound :
    ∀ (n : Nat) (f : Fin n → Nat),
      (∀ i, 3 ≤ f i) →
      sumFin n (fun i => 2 * (f i - 2)) + 4 * n = 2 * sumFin n f
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    dsimp [sumFin]
    have h0 := hf 0
    have ih := sumFin_face_bound n (fun i => f i.succ) (fun i => hf i.succ)
    omega

private theorem cauchy_equal_dihedral (E Angle : Type) (M : CauchyPolyhedronModel E Angle) :
    M.nv = 0 ∧ (∀ e : E, M.θ e = M.θ₀) ∧ (∀ e₁ e₂ : E, M.θ e₁ = M.θ e₂) := by
  have hnv : M.nv = 0 := by
    by_contra hne
    have hpos : 1 ≤ M.nv := Nat.pos_of_ne_zero hne
    have hlow : 4 * M.nv ≤ sumFin M.nv (fun v => cyclicChanges (M.vSigns v)) := by
      have h1 := sumFin_le_sumFin M.nv (fun _ => 4) (fun v => cyclicChanges (M.vSigns v))
        M.cauchy_arm_lemma
      rw [sumFin_const, Nat.mul_comm] at h1
      exact h1
    have hup : sumFin M.nf (fun f => cyclicChanges (M.fSigns f)) ≤
        sumFin M.nf (fun f => 2 * ((M.fSigns f).length - 2)) :=
      sumFin_le_sumFin M.nf _ _ (fun f =>
        cyclicChanges_le_face_bound (M.fSigns f) (M.face_deg_ge_three f))
    have hfb := sumFin_face_bound M.nf (fun f => (M.fSigns f).length) M.face_deg_ge_three
    have hhand := M.handshaking
    have hdual := M.corner_duality
    have heul := M.euler_active hpos
    omega
  have hall : ∀ e : E, M.θ e = M.θ₀ := by
    intro e
    apply (M.zero_iff_eq e).mp
    by_contra hnz
    have h1 := M.nonzero_implies_active ⟨e, hnz⟩
    omega
  exact ⟨hnv, hall, fun e₁ e₂ => (hall e₁).trans (hall e₂).symm⟩

end OMA.P_mo_509005

theorem OMA.solution : type_of% @OMA.S_mo_509005.main := by
  open OMA.S_mo_509005 OMA.P_mo_509005 in
  exact ⟨schlafli_classification, cyclicChanges_le_two_of_le_three,
    cyclicChanges_le_face_bound, cauchy_equal_dihedral⟩
