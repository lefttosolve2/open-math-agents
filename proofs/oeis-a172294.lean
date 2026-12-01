import OMAStatements.S_oeis_a172294

namespace OMA.S_oeis_a172294

lemma radius_bounds (n : ℕ) (hn : 0 < n) :
    0 < radius n ∧ shellStart (radius n) ≤ n ∧ n < (2 * radius n + 1)^2 := by
  unfold radius shellStart
  have hpos := Nat.sqrt_pos.mpr hn
  have hlo : 2 * ((Nat.sqrt n + 1)/2) - 1 ≤ Nat.sqrt n := by omega
  have hhi : Nat.sqrt n < 2 * ((Nat.sqrt n + 1)/2) + 1 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · have := Nat.le_sqrt.mp hlo
    nlinarith
  · have := Nat.sqrt_lt.mp hhi
    nlinarith

lemma position_shell (r t : ℕ) (hr : 0 < r) (ht : t < 8*r) :
    spiralPosition (shellStart r + t) = shellPosition r t := by
  have he : (2*r-1)^2 + 8*r = (2*r+1)^2 := by
    have : 2*r-1+1 = 2*r := by omega
    nlinarith
  have hn : 0 < shellStart r + t := by
    unfold shellStart
    have : 0 < 2*r-1 := by omega
    positivity
  have hlo : 2*r-1 ≤ Nat.sqrt (shellStart r + t) := by
    apply Nat.le_sqrt.mpr
    unfold shellStart
    nlinarith
  have hhi : Nat.sqrt (shellStart r + t) < 2*r+1 := by
    apply Nat.sqrt_lt.mpr
    unfold shellStart
    nlinarith
  have hr' : radius (shellStart r + t) = r := by
    unfold radius
    omega
  unfold spiralPosition
  rw [if_neg (Nat.ne_of_gt hn), hr', Nat.add_sub_cancel_left]

lemma shell_step (r t : ℕ) (hr : 0 < r) (ht : t+1 < 8*r) :
    adjacent (shellPosition r t) (shellPosition r (t+1)) := by
  unfold shellPosition
  split_ifs <;> unfold adjacent <;> push_cast <;> omega

lemma adjacent_symm {a b : ℤ × ℤ} (h : adjacent a b) : adjacent b a := by
  unfold adjacent at *
  tauto

lemma spiral_step (n : ℕ) : adjacent (spiralPosition n) (spiralPosition (n+1)) := by
  by_cases hn : n = 0
  · subst n
    norm_num [spiralPosition, radius, shellStart, shellPosition, adjacent]
  have hb := radius_bounds n (by omega)
  let r := radius n
  let t := n - shellStart r
  have hr : 0 < r := hb.1
  have hn' : n = shellStart r + t := by dsimp [r,t]; omega
  have he : shellStart r + 8*r = (2*r+1)^2 := by
    unfold shellStart
    have : 2*r-1+1 = 2*r := by omega
    nlinarith
  have ht : t < 8*r := by
    have h := hb.2.2
    change n < (2*r+1)^2 at h
    omega
  rw [hn', position_shell r t hr ht]
  by_cases hs : t+1 < 8*r
  · rw [show shellStart r + t + 1 = shellStart r + (t+1) by omega,
      position_shell r (t+1) hr hs]
    exact shell_step r t hr hs
  · have ht' : t = 8*r-1 := by omega
    have he' : shellStart r + t + 1 = shellStart (r+1) + 0 := by
      unfold shellStart at *
      have : 2*(r+1)-1 = 2*r+1 := by omega
      rw [this]
      omega
    rw [he', position_shell (r+1) 0 (by omega) (by omega), ht']
    unfold shellPosition
    split_ifs <;> unfold adjacent <;> push_cast <;> omega

end OMA.S_oeis_a172294

theorem OMA.solution : type_of% @OMA.S_oeis_a172294.main := by
  intro h
  apply Set.infinite_of_not_bddAbove
  rw [not_bddAbove_iff]
  intro b
  obtain ⟨n, hn, hnb⟩ := h.exists_gt (b+2)
  have hn0 : n-1+1 = n := by omega
  have hp : (n-1).Prime := hn (n-1) (by
    have h := OMA.S_oeis_a172294.spiral_step (n-1)
    rw [hn0] at h
    exact OMA.S_oeis_a172294.adjacent_symm h)
  have hq : (n+1).Prime := hn (n+1) (OMA.S_oeis_a172294.spiral_step n)
  refine ⟨n-1, ⟨hp, ?_⟩, by omega⟩
  convert hq using 1 <;> omega
