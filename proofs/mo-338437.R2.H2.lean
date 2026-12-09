import OMAReductions.R_mo_338437_R2

/-!
# Periodic color words forced by recovery from a forward isometry orbit

Among C+1 consecutive windows two agree, where C is the size of the window
alphabet. Determinism lets us move this coincidence backwards to every earlier
starting position. Looking far enough ahead lets us compare times zero and C!,
a multiple of every possible positive gap between the two coincident windows.
-/

namespace OrbitWindows

open OMA.S_mo_338437

private theorem common_period {β : Type*} [Fintype β] (w : ℕ → β)
    (back : ∀ i j, w (i+1) = w (j+1) → w i = w j) :
    w 0 = w (Fintype.card β).factorial := by
  let C := Fintype.card β
  let M := C.factorial
  obtain ⟨i,j,ne,hij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (C+1) => w (M+t.val)) (by simp [C])
  obtain ⟨p,q,lt,eq⟩ : ∃ p q : Fin (C+1), p < q ∧ w (M+p.val) = w (M+q.val) := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact ⟨i,j,lt,hij⟩
    · exact ⟨j,i,gt,hij.symm⟩
  let d := q.val-p.val
  have pos : 0 < d := Nat.sub_pos_of_lt lt
  have bound : d ≤ C := by have := q.isLt; dsimp [d]; omega
  have down (n t : ℕ) (h : w (n+t) = w (n+t+d)) : w n = w (n+d) := by
    induction t with
    | zero => simpa using h
    | succ t ih =>
      apply ih
      apply back
      simpa only [Nat.add_succ, Nat.succ_add] using h
  have step (n : ℕ) (hn : n ≤ M) : w n = w (n+d) := by
    apply down n (M+p.val-n)
    have he : n + (M+p.val-n) = M+p.val := by omega
    have hf : M+p.val+d = M+q.val := by
      dsimp [d]
      change p.val < q.val at lt
      omega
    rwa [he,hf]
  obtain ⟨l,hl⟩ := Nat.dvd_factorial pos bound
  have walk (t : ℕ) (ht : t ≤ l) : w 0 = w (d*t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ]
      apply (ih (by omega)).trans
      apply step
      exact (Nat.mul_le_mul_left d (by omega : t ≤ l)).trans hl.ge
  simpa only [← hl] using walk l le_rfl

private noncomputable def moved (T e : Plane ≃ᵢ Plane) : ℕ → Plane ≃ᵢ Plane
  | 0 => e
  | n+1 => T.trans (moved T e n)

private theorem moved_apply (T e : Plane ≃ᵢ Plane) (n : ℕ) (x : Plane) :
    moved T e n x = e (T^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (T x)

theorem orbit : OMA.R_mo_338437_R2.H2 := by
  classical
  intro N hN s T A recover e
  let bit (i : ℕ) := decide (e (T^[i] s) ∈ A)
  let w (i : ℕ) := fun k : Fin N => bit (i+k.val)
  have back (i j : ℕ) (h : w (i+1) = w (j+1)) : w i = w j := by
    have tail (k : ℕ) (hk : k < N) : bit (i+(k+1)) = bit (j+(k+1)) := by
      simpa only [w, Nat.add_assoc, Nat.add_comm 1 k] using congrFun h ⟨k,hk⟩
    have same := recover (moved T e i) (moved T e j) (by
      intro k hk
      simpa only [moved_apply, ← Function.iterate_add_apply, bit, decide_eq_decide] using tail k hk)
    funext k
    change bit (i+k.val) = bit (j+k.val)
    obtain ⟨k,hk⟩ := k
    cases k with
    | zero => simpa [bit,moved_apply] using same
    | succ k => exact tail k (by omega)
  have h := congrFun (common_period w back) ⟨0,hN⟩
  simpa [w,bit] using h.symm

end OrbitWindows

theorem OMA.solution : OMA.R_mo_338437_R2.H2 := OrbitWindows.orbit
