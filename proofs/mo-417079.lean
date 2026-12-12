import OMAStatements.S_mo_417079

namespace OMA.S_mo_417079

/-! ### Finite sum and formal power series differential algebra helpers -/

private lemma sumUpTo_congr {n : ℕ} {f g : ℕ → ℚ} (h : ∀ k, k ≤ n → f k = g k) :
    sumUpTo n f = sumUpTo n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
      simp only [sumUpTo]
      rw [ih (fun k hk => h k (Nat.le_succ_of_le hk)), h (m + 1) (Nat.le_refl _)]

private lemma sumUpTo_add (n : ℕ) (f g : ℕ → ℚ) :
    sumUpTo n (fun k => f k + g k) = sumUpTo n f + sumUpTo n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumUpTo]
      rw [ih]
      ring

private lemma sumUpTo_mul_left (n : ℕ) (a : ℚ) (f : ℕ → ℚ) :
    sumUpTo n (fun k => a * f k) = a * sumUpTo n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumUpTo]
      rw [ih]
      ring

private lemma sumUpTo_mul_right (n : ℕ) (f : ℕ → ℚ) (a : ℚ) :
    sumUpTo n (fun k => f k * a) = sumUpTo n f * a := by
  induction n with
  | zero => rfl
  | succ m ih =>
      simp only [sumUpTo]
      rw [ih]
      ring

private lemma sumUpTo_shift (n : ℕ) (f : ℕ → ℚ) :
    sumUpTo (n + 1) f = f 0 + sumUpTo n (fun k => f (k + 1)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
      change sumUpTo (m + 1) f + f (m + 1 + 1) =
        f 0 + (sumUpTo m (fun k => f (k + 1)) + f (m + 1 + 1))
      rw [ih]
      ring

private lemma sumUpTo_rev (n : ℕ) (f : ℕ → ℚ) :
    sumUpTo n (fun k => f (n - k)) = sumUpTo n f := by
  induction n generalizing f with
  | zero => rfl
  | succ m ih =>
      rw [sumUpTo_shift]
      simp only [Nat.sub_zero, sumUpTo]
      have h1 : sumUpTo m (fun k => f (m + 1 - (k + 1))) = sumUpTo m (fun k => f (m - k)) := by
        apply sumUpTo_congr
        intro k _
        have : m + 1 - (k + 1) = m - k := by omega
        rw [this]
      rw [h1, ih f]
      ring

private lemma sumUpTo_tri_swap (n : ℕ) (F : ℕ → ℕ → ℚ) :
    sumUpTo n (fun k => sumUpTo k (fun j => F j (k - j))) =
    sumUpTo n (fun j => sumUpTo (n - j) (fun m => F j m)) := by
  induction n with
  | zero => rfl
  | succ N ih =>
      change sumUpTo N (fun k => sumUpTo k (fun j => F j (k - j))) +
        sumUpTo (N + 1) (fun j => F j (N + 1 - j)) =
        sumUpTo N (fun j => sumUpTo (N + 1 - j) (fun m => F j m)) +
        sumUpTo (N + 1 - (N + 1)) (fun m => F (N + 1) m)
      rw [ih]
      have hdiag : sumUpTo (N + 1) (fun j => F j (N + 1 - j)) =
          sumUpTo N (fun j => F j (N + 1 - j)) + F (N + 1) 0 := by
        simp only [sumUpTo, Nat.sub_self]
      have hlast : sumUpTo (N + 1 - (N + 1)) (fun m => F (N + 1) m) = F (N + 1) 0 := by
        simp only [Nat.sub_self, sumUpTo]
      rw [hdiag, hlast]
      have hstep : sumUpTo N (fun j => sumUpTo (N + 1 - j) (fun m => F j m)) =
          sumUpTo N (fun j => sumUpTo (N - j) (fun m => F j m) + F j (N + 1 - j)) := by
        apply sumUpTo_congr
        intro j hj
        have hsub : N + 1 - j = (N - j) + 1 := by omega
        rw [hsub]
        rfl
      rw [hstep, sumUpTo_add]
      ring

private lemma serMul_comm (f g : ℕ → ℚ) : serMul f g = serMul g f := by
  funext n
  unfold serMul
  rw [← sumUpTo_rev n (fun k => g k * f (n - k))]
  apply sumUpTo_congr
  intro k hk
  have hsub : n - (n - k) = k := by omega
  rw [hsub]
  ring

private lemma serMul_assoc (f g h : ℕ → ℚ) :
    serMul (serMul f g) h = serMul f (serMul g h) := by
  funext n
  unfold serMul
  have hL : sumUpTo n (fun k => sumUpTo k (fun j => f j * g (k - j)) * h (n - k)) =
      sumUpTo n (fun k => sumUpTo k (fun j => f j * g (k - j) * h (n - k))) := by
    apply sumUpTo_congr
    intro k _
    rw [← sumUpTo_mul_right]
  rw [hL]
  have hF : sumUpTo n (fun k => sumUpTo k (fun j => f j * g (k - j) * h (n - k))) =
      sumUpTo n (fun j => sumUpTo (n - j) (fun m => f j * g m * h (n - (j + m)))) := by
    have h1 := sumUpTo_tri_swap n (fun j m => f j * g m * h (n - (j + m)))
    rw [← h1]
    apply sumUpTo_congr
    intro k _
    apply sumUpTo_congr
    intro j hj
    have hadd : j + (k - j) = k := by omega
    rw [hadd]
  rw [hF]
  apply sumUpTo_congr
  intro j _
  rw [← sumUpTo_mul_left]
  apply sumUpTo_congr
  intro m _
  have hsub : n - (j + m) = n - j - m := by omega
  rw [hsub]
  ring

private lemma serMul_left_comm (a b c : ℕ → ℚ) :
    serMul a (serMul b c) = serMul b (serMul a c) := by
  rw [← serMul_assoc, serMul_comm a b, serMul_assoc]

private lemma serMul_add (f g h : ℕ → ℚ) :
    serMul f (serAdd g h) = serAdd (serMul f g) (serMul f h) := by
  funext n
  unfold serMul serAdd
  rw [← sumUpTo_add]
  apply sumUpTo_congr
  intro k _
  ring

private lemma serAdd_mul (f g h : ℕ → ℚ) :
    serMul (serAdd f g) h = serAdd (serMul f h) (serMul g h) := by
  rw [serMul_comm, serMul_add, serMul_comm h f, serMul_comm h g]

private lemma serMul_sub (f g h : ℕ → ℚ) :
    serMul f (serSub g h) = serSub (serMul f g) (serMul f h) := by
  funext n
  unfold serMul serSub
  have hsub : sumUpTo n (fun k => f k * (g (n - k) - h (n - k))) =
      sumUpTo n (fun k => f k * g (n - k) + -(f k * h (n - k))) := by
    apply sumUpTo_congr
    intro k _
    ring
  rw [hsub, sumUpTo_add]
  have hneg : sumUpTo n (fun k => -(f k * h (n - k))) = -sumUpTo n (fun k => f k * h (n - k)) := by
    have h1 : sumUpTo n (fun k => -(f k * h (n - k))) =
        sumUpTo n (fun k => (-1 : ℚ) * (f k * h (n - k))) := by
      apply sumUpTo_congr; intro k _; ring
    rw [h1, sumUpTo_mul_left]
    ring
  rw [hneg]
  ring

private lemma serSub_mul (f g h : ℕ → ℚ) :
    serMul (serSub f g) h = serSub (serMul f h) (serMul g h) := by
  rw [serMul_comm, serMul_sub, serMul_comm h f, serMul_comm h g]

private lemma serMul_zero (f : ℕ → ℚ) : serMul f serZero = serZero := by
  funext n
  unfold serMul serZero
  induction n with
  | zero => simp [sumUpTo]
  | succ m ih =>
      change sumUpTo m (fun k => f k * 0) + f (m + 1) * 0 = 0
      rw [ih]
      ring

private lemma zero_serMul (f : ℕ → ℚ) : serMul serZero f = serZero := by
  rw [serMul_comm, serMul_zero]

private lemma serMul_one (f : ℕ → ℚ) : serMul f serOne = f := by
  funext n
  unfold serMul serOne
  have hzero : ∀ m, m < n → sumUpTo m (fun k => f k * (if n - k = 0 then (1 : ℚ) else 0)) = 0 := by
    intro m hm
    induction m with
    | zero =>
        have hne : n - 0 ≠ 0 := by omega
        simp only [sumUpTo, hne, ↓reduceIte, mul_zero]
    | succ r ih =>
        have hne : n - (r + 1) ≠ 0 := by omega
        simp only [sumUpTo, hne, ↓reduceIte, mul_zero, add_zero]
        exact ih (by omega)
  cases n with
  | zero => simp [sumUpTo]
  | succ m =>
      simp only [sumUpTo, Nat.sub_self, ↓reduceIte, mul_one]
      rw [hzero m (Nat.lt_succ_self m), zero_add]

private lemma one_serMul (f : ℕ → ℚ) : serMul serOne f = f := by
  rw [serMul_comm, serMul_one]

private lemma serMul_smul_right (c : ℚ) (f g : ℕ → ℚ) :
    serMul f (serSmul c g) = serSmul c (serMul f g) := by
  funext n
  unfold serMul serSmul
  rw [← sumUpTo_mul_left]
  apply sumUpTo_congr
  intro k _
  ring

private lemma serMul_smul_left (c : ℚ) (f g : ℕ → ℚ) :
    serMul (serSmul c f) g = serSmul c (serMul f g) := by
  rw [serMul_comm, serMul_smul_right, serMul_comm]

private lemma serDeriv_add (f g : ℕ → ℚ) :
    serDeriv (serAdd f g) = serAdd (serDeriv f) (serDeriv g) := by
  funext n; unfold serDeriv serAdd; ring

private lemma serDeriv_sub (f g : ℕ → ℚ) :
    serDeriv (serSub f g) = serSub (serDeriv f) (serDeriv g) := by
  funext n; unfold serDeriv serSub; ring

private lemma serDeriv_smul (c : ℚ) (f : ℕ → ℚ) :
    serDeriv (serSmul c f) = serSmul c (serDeriv f) := by
  funext n; unfold serDeriv serSmul; ring

private lemma serDeriv_mul (f g : ℕ → ℚ) :
    serDeriv (serMul f g) = serAdd (serMul (serDeriv f) g) (serMul f (serDeriv g)) := by
  funext n
  unfold serDeriv serMul serAdd
  rw [← sumUpTo_mul_left]
  have hsplit : sumUpTo (n + 1) (fun k => ((n : ℚ) + 1) * (f k * g (n + 1 - k))) =
      sumUpTo (n + 1) (fun k => (k : ℚ) * f k * g (n + 1 - k) +
        f k * ((n + 1 - k : ℕ) : ℚ) * g (n + 1 - k)) := by
    apply sumUpTo_congr
    intro k hk
    have hsum : (k : ℚ) + ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 := by
      have hnat : k + (n + 1 - k) = n + 1 := by omega
      have hcast := congrArg (fun m : ℕ => (m : ℚ)) hnat
      simp only [Nat.cast_add, Nat.cast_one] at hcast
      exact hcast
    calc ((n : ℚ) + 1) * (f k * g (n + 1 - k))
        = ((k : ℚ) + ((n + 1 - k : ℕ) : ℚ)) * (f k * g (n + 1 - k)) := by rw [hsum]
      _ = (k : ℚ) * f k * g (n + 1 - k) + f k * ((n + 1 - k : ℕ) : ℚ) * g (n + 1 - k) := by ring
  rw [hsplit, sumUpTo_add]
  have h1 : sumUpTo (n + 1) (fun k => (k : ℚ) * f k * g (n + 1 - k)) =
      sumUpTo n (fun j => (((j : ℚ) + 1) * f (j + 1)) * g (n - j)) := by
    rw [sumUpTo_shift]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    apply sumUpTo_congr
    intro j _
    have hsub : n + 1 - (j + 1) = n - j := by omega
    rw [hsub]
    simp only [Nat.cast_add, Nat.cast_one]
  have h2 : sumUpTo (n + 1) (fun k => f k * ((n + 1 - k : ℕ) : ℚ) * g (n + 1 - k)) =
      sumUpTo n (fun k => f k * ((((n - k : ℕ) : ℚ) + 1) * g (n - k + 1))) := by
    simp only [sumUpTo, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    apply sumUpTo_congr
    intro k hk
    have hsub : n + 1 - k = (n - k) + 1 := by omega
    rw [hsub]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  rw [h1, h2]

/-! ### Part (1): Dorfman–Courant dictionary and determination of 𝒟 -/

private lemma part1_dict :
    ∀ α β : (ℕ → ℚ) × (ℕ → ℚ),
      dorfman α β = secAdd (courant α β) (diffD (pair α β)) ∧
      courant α β = secNeg (courant β α) ∧
      secAdd (dorfman α β) (dorfman β α) = secQSmul 2 (diffD (pair α β)) := by
  intro α β
  have hsymm : secAdd (dorfman α β) (dorfman β α) = secQSmul 2 (diffD (pair α β)) := by
    apply Prod.ext
    · funext n
      simp only [secAdd, dorfman, secQSmul, diffD, serAdd, serSub, serSmul, serZero]
      ring
    · change serAdd (serDeriv (serMul α.1 β.2)) (serDeriv (serMul β.1 α.2)) =
        serSmul 2 (serDeriv (serSmul (1 / 2) (serAdd (serMul α.1 β.2) (serMul β.1 α.2))))
      rw [serDeriv_smul, serDeriv_add]
      funext n
      unfold serAdd serSmul
      ring
  refine ⟨?_, ?_, hsymm⟩
  · apply Prod.ext
    · funext n
      simp only [dorfman, secAdd, courant, secQSmul, secSub, diffD, serAdd, serSub, serSmul, serZero]
      ring
    · change serDeriv (serMul α.1 β.2) =
        serAdd (serSmul (1 / 2) (serSub (serDeriv (serMul α.1 β.2)) (serDeriv (serMul β.1 α.2))))
               (serDeriv (serSmul (1 / 2) (serAdd (serMul α.1 β.2) (serMul β.1 α.2))))
      rw [serDeriv_smul, serDeriv_add]
      funext n
      unfold serAdd serSub serSmul
      ring
  · apply Prod.ext <;> funext n <;>
      simp only [courant, secNeg, secQSmul, secSub, serNeg, serSmul, serSub] <;> ring

private lemma part1_D_from_pair :
    ∀ (f : ℕ → ℚ) (α : (ℕ → ℚ) × (ℕ → ℚ)),
      pair (diffD f) α = serSmul (1 / 2) (anchor α f) := by
  intro f α
  unfold pair diffD anchor
  rw [zero_serMul]
  funext n
  unfold serSmul serAdd serZero
  ring

/-! ### Part (2): The three Dorfman axioms on E = T𝔸¹ ⊕ T*𝔸¹ -/

private lemma part2_leibniz :
    ∀ α β γ : (ℕ → ℚ) × (ℕ → ℚ),
      dorfman α (dorfman β γ) = secAdd (dorfman (dorfman α β) γ) (dorfman β (dorfman α γ)) := by
  intro α β γ
  rcases α with ⟨X, ξ⟩; rcases β with ⟨Y, η⟩; rcases γ with ⟨Z, ζ⟩
  apply Prod.ext
  · change serSub (serMul X (serDeriv (serSub (serMul Y (serDeriv Z)) (serMul Z (serDeriv Y)))))
                  (serMul (serSub (serMul Y (serDeriv Z)) (serMul Z (serDeriv Y))) (serDeriv X)) =
      serAdd (serSub (serMul (serSub (serMul X (serDeriv Y)) (serMul Y (serDeriv X))) (serDeriv Z))
                     (serMul Z (serDeriv (serSub (serMul X (serDeriv Y)) (serMul Y (serDeriv X))))))
             (serSub (serMul Y (serDeriv (serSub (serMul X (serDeriv Z)) (serMul Z (serDeriv X)))))
                     (serMul (serSub (serMul X (serDeriv Z)) (serMul Z (serDeriv X))) (serDeriv Y)))
    simp only [serDeriv_sub, serDeriv_mul, serMul_sub, serSub_mul, serMul_add, serMul_assoc]
    rw [serMul_left_comm Y X (serDeriv (serDeriv Z)),
        serMul_left_comm Z X (serDeriv (serDeriv Y)),
        serMul_left_comm Z Y (serDeriv (serDeriv X)),
        serMul_comm (serDeriv Z) (serDeriv Y),
        serMul_comm (serDeriv Z) (serDeriv X),
        serMul_comm (serDeriv Y) (serDeriv X)]
    funext n
    unfold serAdd serSub
    ring
  · change serDeriv (serMul X (serDeriv (serMul Y ζ))) =
      serAdd (serDeriv (serMul (serSub (serMul X (serDeriv Y)) (serMul Y (serDeriv X))) ζ))
             (serDeriv (serMul Y (serDeriv (serMul X ζ))))
    rw [← serDeriv_add]
    congr 1
    simp only [serDeriv_mul, serMul_add, serSub_mul, serMul_assoc]
    rw [serMul_left_comm Y X (serDeriv ζ)]
    funext n
    unfold serAdd serSub
    ring

private lemma part2_metric :
    ∀ α β₁ β₂ : (ℕ → ℚ) × (ℕ → ℚ),
      anchor α (pair β₁ β₂) = serAdd (pair (dorfman α β₁) β₂) (pair β₁ (dorfman α β₂)) := by
  intro α β₁ β₂
  rcases α with ⟨X, ξ⟩; rcases β₁ with ⟨Y, η⟩; rcases β₂ with ⟨Z, ζ⟩
  unfold anchor pair dorfman
  simp only [serDeriv_smul, serDeriv_add, serDeriv_mul, serMul_smul_right,
             serMul_add, serSub_mul, serMul_assoc]
  rw [serMul_left_comm Z X (serDeriv η), serMul_left_comm Y X (serDeriv ζ)]
  funext n
  unfold serSmul serAdd serSub
  ring

/-! ### Part (3): All five Roytenberg–Weinstein axioms -/

private lemma dorfman_diffD_left (f : ℕ → ℚ) (α : (ℕ → ℚ) × (ℕ → ℚ)) :
    dorfman (diffD f) α = (serZero, serZero) := by
  apply Prod.ext
  · change serSub (serMul serZero (serDeriv α.1)) (serMul α.1 (serDeriv serZero)) = serZero
    rw [zero_serMul]
    have hdz : serDeriv serZero = serZero := by funext n; unfold serDeriv serZero; ring
    rw [hdz, serMul_zero]
    funext n; unfold serSub serZero; ring
  · change serDeriv (serMul serZero α.2) = serZero
    rw [zero_serMul]
    funext n; unfold serDeriv serZero; ring

private lemma part3_CA1 :
    ∀ α₁ α₂ α₃ : (ℕ → ℚ) × (ℕ → ℚ),
      secAdd (secAdd (courant (courant α₁ α₂) α₃) (courant (courant α₂ α₃) α₁))
             (courant (courant α₃ α₁) α₂) =
        diffD (nijenhuisT α₁ α₂ α₃) := by
  intro α₁ α₂ α₃
  -- Use Dorfman–Courant dictionary and left Leibniz
  have hbr_dorf : ∀ u v w : (ℕ → ℚ) × (ℕ → ℚ),
      dorfman (courant u v) w = dorfman (dorfman u v) w := by
    intro u v w
    have hdict := (part1_dict u v).1
    have hadd_left : ∀ a b c : (ℕ → ℚ) × (ℕ → ℚ),
        dorfman (secAdd a b) c = secAdd (dorfman a c) (dorfman b c) := by
      intro a b c
      apply Prod.ext
      · change serSub (serMul (serAdd a.1 b.1) (serDeriv c.1))
                      (serMul c.1 (serDeriv (serAdd a.1 b.1))) =
          serAdd (serSub (serMul a.1 (serDeriv c.1)) (serMul c.1 (serDeriv a.1)))
                 (serSub (serMul b.1 (serDeriv c.1)) (serMul c.1 (serDeriv b.1)))
        rw [serAdd_mul, serDeriv_add, serMul_add]
        funext n; unfold serAdd serSub; ring
      · change serDeriv (serMul (serAdd a.1 b.1) c.2) =
          serAdd (serDeriv (serMul a.1 c.2)) (serDeriv (serMul b.1 c.2))
        rw [serAdd_mul, serDeriv_add]
    rw [hdict, hadd_left, dorfman_diffD_left]
    apply Prod.ext <;> funext n <;> simp only [secAdd, serAdd, serZero, add_zero]
  have h1 := part2_leibniz α₁ α₂ α₃
  have h2 := part2_leibniz α₂ α₃ α₁
  have h3 := part2_leibniz α₃ α₁ α₂
  have hd_sub : ∀ u v w : (ℕ → ℚ) × (ℕ → ℚ),
      dorfman u (courant v w) = secQSmul (1 / 2) (secSub (dorfman u (dorfman v w)) (dorfman u (dorfman w v))) := by
    intro u v w
    apply Prod.ext
    · change serSub (serMul u.1 (serDeriv (serSmul (1 / 2) (serSub (dorfman v w).1 (dorfman w v).1))))
                    (serMul (serSmul (1 / 2) (serSub (dorfman v w).1 (dorfman w v).1)) (serDeriv u.1)) =
        serSmul (1 / 2) (serSub (serSub (serMul u.1 (serDeriv (dorfman v w).1)) (serMul (dorfman v w).1 (serDeriv u.1)))
                                (serSub (serMul u.1 (serDeriv (dorfman w v).1)) (serMul (dorfman w v).1 (serDeriv u.1))))
      rw [serDeriv_smul, serDeriv_sub, serMul_smul_right, serMul_smul_left, serMul_sub, serSub_mul]
      funext n; unfold serSmul serSub; ring
    · change serDeriv (serMul u.1 (serSmul (1 / 2) (serSub (dorfman v w).2 (dorfman w v).2))) =
        serSmul (1 / 2) (serSub (serDeriv (serMul u.1 (dorfman v w).2)) (serDeriv (serMul u.1 (dorfman w v).2)))
      rw [serMul_smul_right, serMul_sub, serDeriv_smul, serDeriv_sub]
  have hs1 := (part1_dict α₁ (courant α₂ α₃)).2.2
  have hs2 := (part1_dict α₂ (courant α₃ α₁)).2.2
  have hs3 := (part1_dict α₃ (courant α₁ α₂)).2.2
  have hpair_symm : ∀ u v : (ℕ → ℚ) × (ℕ → ℚ), pair u v = pair v u := by
    intro u v; funext n; unfold pair serSmul serAdd; ring
  have hc1 := (part1_dict (courant α₁ α₂) α₃).1
  have hc2 := (part1_dict (courant α₂ α₃) α₁).1
  have hc3 := (part1_dict (courant α₃ α₁) α₂).1
  have hd1 := hd_sub α₁ α₂ α₃
  have hd2 := hd_sub α₂ α₃ α₁
  have hd3 := hd_sub α₃ α₁ α₂
  rw [hbr_dorf α₁ α₂ α₃] at hc1 hs3
  rw [hbr_dorf α₂ α₃ α₁] at hc2 hs1
  rw [hbr_dorf α₃ α₁ α₂] at hc3 hs2
  rw [hpair_symm α₁ (courant α₂ α₃)] at hs1
  rw [hpair_symm α₂ (courant α₃ α₁)] at hs2
  rw [hpair_symm α₃ (courant α₁ α₂)] at hs3
  apply Prod.ext
  · funext n
    have e1 := congrArg (fun p => p.1 n) h1
    have e2 := congrArg (fun p => p.1 n) h2
    have e3 := congrArg (fun p => p.1 n) h3
    have f1 := congrArg (fun p => p.1 n) hd1
    have f2 := congrArg (fun p => p.1 n) hd2
    have f3 := congrArg (fun p => p.1 n) hd3
    have g1 := congrArg (fun p => p.1 n) hs1
    have g2 := congrArg (fun p => p.1 n) hs2
    have g3 := congrArg (fun p => p.1 n) hs3
    have k1 := congrArg (fun p => p.1 n) hc1
    have k2 := congrArg (fun p => p.1 n) hc2
    have k3 := congrArg (fun p => p.1 n) hc3
    simp only [secAdd, secSub, secQSmul, diffD, serAdd, serSub, serSmul, serZero]
      at e1 e2 e3 f1 f2 f3 g1 g2 g3 k1 k2 k3 ⊢
    calc (courant (courant α₁ α₂) α₃).1 n + (courant (courant α₂ α₃) α₁).1 n +
           (courant (courant α₃ α₁) α₂).1 n
        = ((dorfman (dorfman α₁ α₂) α₃).1 n + (dorfman (dorfman α₂ α₃) α₁).1 n +
           (dorfman (dorfman α₃ α₁) α₂).1 n) := by rw [k1, k2, k3]; ring
      _ = (1 / 3 : ℚ) * (3 * ((dorfman (dorfman α₁ α₂) α₃).1 n +
           (dorfman (dorfman α₂ α₃) α₁).1 n + (dorfman (dorfman α₃ α₁) α₂).1 n)) := by ring
      _ = (1 / 3 : ℚ) * (2 * ((dorfman α₁ (courant α₂ α₃)).1 n + (dorfman (dorfman α₂ α₃) α₁).1 n +
           ((dorfman α₂ (courant α₃ α₁)).1 n + (dorfman (dorfman α₃ α₁) α₂).1 n) +
           ((dorfman α₃ (courant α₁ α₂)).1 n + (dorfman (dorfman α₁ α₂) α₃).1 n))) := by
            rw [f1, f2, f3, e1, e2, e3]; ring
      _ = 0 := by rw [g1, g2, g3]; ring
  · funext n
    have e1 := congrArg (fun p => p.2 n) h1
    have e2 := congrArg (fun p => p.2 n) h2
    have e3 := congrArg (fun p => p.2 n) h3
    have f1 := congrArg (fun p => p.2 n) hd1
    have f2 := congrArg (fun p => p.2 n) hd2
    have f3 := congrArg (fun p => p.2 n) hd3
    have g1 := congrArg (fun p => p.2 n) hs1
    have g2 := congrArg (fun p => p.2 n) hs2
    have g3 := congrArg (fun p => p.2 n) hs3
    have k1 := congrArg (fun p => p.2 n) hc1
    have k2 := congrArg (fun p => p.2 n) hc2
    have k3 := congrArg (fun p => p.2 n) hc3
    have hD : (diffD (nijenhuisT α₁ α₂ α₃)).2 n =
        (1 / 3 : ℚ) * ((diffD (pair (courant α₁ α₂) α₃)).2 n +
          (diffD (pair (courant α₂ α₃) α₁)).2 n +
          (diffD (pair (courant α₃ α₁) α₂)).2 n) := by
      change serDeriv (serSmul (1 / 3) (serAdd (serAdd (pair (courant α₁ α₂) α₃) (pair (courant α₂ α₃) α₁))
        (pair (courant α₃ α₁) α₂))) n = _
      rw [serDeriv_smul, serDeriv_add, serDeriv_add]
      rfl
    rw [hD]
    simp only [secAdd, secSub, secQSmul, serAdd, serSub, serSmul]
      at e1 e2 e3 f1 f2 f3 g1 g2 g3 k1 k2 k3 ⊢
    have h3sum : 3 * ((dorfman (dorfman α₁ α₂) α₃).2 n +
        (dorfman (dorfman α₂ α₃) α₁).2 n + (dorfman (dorfman α₃ α₁) α₂).2 n) =
        4 * ((diffD (pair (courant α₁ α₂) α₃)).2 n +
             (diffD (pair (courant α₂ α₃) α₁)).2 n +
             (diffD (pair (courant α₃ α₁) α₂)).2 n) := by
      calc 3 * ((dorfman (dorfman α₁ α₂) α₃).2 n +
            (dorfman (dorfman α₂ α₃) α₁).2 n + (dorfman (dorfman α₃ α₁) α₂).2 n)
          = 2 * ((dorfman α₁ (courant α₂ α₃)).2 n + (dorfman (dorfman α₂ α₃) α₁).2 n +
            ((dorfman α₂ (courant α₃ α₁)).2 n + (dorfman (dorfman α₃ α₁) α₂).2 n) +
            ((dorfman α₃ (courant α₁ α₂)).2 n + (dorfman (dorfman α₁ α₂) α₃).2 n)) := by
              rw [f1, f2, f3, e1, e2, e3]; ring
        _ = 4 * ((diffD (pair (courant α₁ α₂) α₃)).2 n +
             (diffD (pair (courant α₂ α₃) α₁)).2 n +
             (diffD (pair (courant α₃ α₁) α₂)).2 n) := by
              rw [g1, g2, g3]; ring
    have hc_sum : (courant (courant α₁ α₂) α₃).2 n + (courant (courant α₂ α₃) α₁).2 n +
        (courant (courant α₃ α₁) α₂).2 n =
        ((dorfman (dorfman α₁ α₂) α₃).2 n + (dorfman (dorfman α₂ α₃) α₁).2 n +
         (dorfman (dorfman α₃ α₁) α₂).2 n) -
        ((diffD (pair (courant α₁ α₂) α₃)).2 n + (diffD (pair (courant α₂ α₃) α₁)).2 n +
         (diffD (pair (courant α₃ α₁) α₂)).2 n) := by
      rw [k1, k2, k3]; ring
    rw [hc_sum]
    calc ((dorfman (dorfman α₁ α₂) α₃).2 n + (dorfman (dorfman α₂ α₃) α₁).2 n +
          (dorfman (dorfman α₃ α₁) α₂).2 n) -
         ((diffD (pair (courant α₁ α₂) α₃)).2 n + (diffD (pair (courant α₂ α₃) α₁)).2 n +
          (diffD (pair (courant α₃ α₁) α₂)).2 n)
        = (1 / 3 : ℚ) * (3 * ((dorfman (dorfman α₁ α₂) α₃).2 n +
          (dorfman (dorfman α₂ α₃) α₁).2 n + (dorfman (dorfman α₃ α₁) α₂).2 n)) -
         ((diffD (pair (courant α₁ α₂) α₃)).2 n + (diffD (pair (courant α₂ α₃) α₁)).2 n +
          (diffD (pair (courant α₃ α₁) α₂)).2 n) := by ring
      _ = (1 / 3 : ℚ) * ((diffD (pair (courant α₁ α₂) α₃)).2 n +
          (diffD (pair (courant α₂ α₃) α₁)).2 n +
          (diffD (pair (courant α₃ α₁) α₂)).2 n) := by rw [h3sum]; ring

private lemma part3_CA2 :
    ∀ (α₁ α₂ : (ℕ → ℚ) × (ℕ → ℚ)) (f : ℕ → ℚ),
      anchor (courant α₁ α₂) f = serSub (anchor α₁ (anchor α₂ f)) (anchor α₂ (anchor α₁ f)) := by
  intro α₁ α₂ f
  rcases α₁ with ⟨X, ξ⟩; rcases α₂ with ⟨Y, η⟩
  unfold anchor courant secQSmul secSub dorfman
  dsimp only
  have h1 : serSmul (1 / 2) (serSub (serSub (serMul X (serDeriv Y)) (serMul Y (serDeriv X)))
      (serSub (serMul Y (serDeriv X)) (serMul X (serDeriv Y)))) =
      serSub (serMul X (serDeriv Y)) (serMul Y (serDeriv X)) := by
    funext n; unfold serSmul serSub; ring
  rw [h1, serSub_mul, serDeriv_mul, serDeriv_mul, serMul_add, serMul_add,
      serMul_assoc X (serDeriv Y) (serDeriv f), serMul_assoc Y (serDeriv X) (serDeriv f),
      serMul_left_comm Y X (serDeriv (serDeriv f))]
  funext n; unfold serAdd serSub; ring

private lemma part3_CA3 :
    ∀ (α₁ α₂ : (ℕ → ℚ) × (ℕ → ℚ)) (f : ℕ → ℚ),
      courant α₁ (secASmul f α₂) =
        secSub (secAdd (secASmul f (courant α₁ α₂)) (secASmul (anchor α₁ f) α₂))
               (secASmul (pair α₁ α₂) (diffD f)) := by
  intro α₁ α₂ f
  rcases α₁ with ⟨X, ξ⟩; rcases α₂ with ⟨Y, η⟩
  apply Prod.ext
  · unfold courant secQSmul secSub dorfman secASmul secAdd anchor pair diffD
    dsimp only
    simp only [serDeriv_mul, serMul_add, serMul_sub, serMul_zero, serMul_smul_right]
    rw [← serMul_assoc X f (serDeriv Y), serMul_comm X f, serMul_assoc f X (serDeriv Y),
        serMul_assoc f Y (serDeriv X), serMul_assoc X (serDeriv f) Y]
    funext n; unfold serSmul serAdd serSub serZero; ring
  · unfold courant secQSmul secSub dorfman secASmul secAdd anchor pair diffD
    dsimp only
    simp only [serMul_smul_right, serMul_smul_left, serAdd_mul, serMul_sub]
    rw [← serMul_assoc X f η, serMul_comm X f, serMul_assoc f X η,
        serMul_assoc f Y ξ, serDeriv_mul f (serMul X η), serDeriv_mul f (serMul Y ξ),
        serMul_comm X (serDeriv f),
        serMul_assoc (serDeriv f) X η,
        serMul_comm (serMul X η) (serDeriv f),
        serMul_comm (serMul Y ξ) (serDeriv f)]
    funext n; unfold serSmul serAdd serSub; ring

private lemma part3_CA4 :
    ∀ (f g : ℕ → ℚ) (α : (ℕ → ℚ) × (ℕ → ℚ)),
      pair (diffD f) (diffD g) = serZero ∧
      anchor (diffD f) g = serZero ∧
      dorfman (diffD f) α = (serZero, serZero) := by
  intro f g α
  refine ⟨?_, ?_, dorfman_diffD_left f α⟩
  · unfold pair diffD
    dsimp only
    rw [zero_serMul, zero_serMul]
    funext n; unfold serSmul serAdd serZero; ring
  · unfold anchor diffD
    exact zero_serMul (serDeriv g)

private lemma part3_CA5 :
    ∀ α β₁ β₂ : (ℕ → ℚ) × (ℕ → ℚ),
      anchor α (pair β₁ β₂) =
        serAdd (pair (secAdd (courant α β₁) (diffD (pair α β₁))) β₂)
               (pair β₁ (secAdd (courant α β₂) (diffD (pair α β₂)))) := by
  intro α β₁ β₂
  rw [← (part1_dict α β₁).1, ← (part1_dict α β₂).1]
  exact part2_metric α β₁ β₂

/-! ### Part (4): Nondegeneracy of the pairing -/

private lemma part4_nondeg :
    ∀ α : (ℕ → ℚ) × (ℕ → ℚ),
      (∀ β : (ℕ → ℚ) × (ℕ → ℚ), pair α β = serZero) → α = (serZero, serZero) := by
  intro α h
  have h1 := h (serZero, serOne)
  have h2 := h (serOne, serZero)
  unfold pair at h1 h2
  rw [serMul_one, zero_serMul] at h1
  rw [serMul_zero, one_serMul] at h2
  apply Prod.ext
  · funext n
    have e := congrArg (fun f => f n) h1
    simp only [serSmul, serAdd, serZero, add_zero] at e
    have hmul : (2 : ℚ) * ((1 / 2 : ℚ) * α.1 n) = (2 : ℚ) * 0 := congrArg (fun x => (2 : ℚ) * x) e
    have hsimp : (2 : ℚ) * ((1 / 2 : ℚ) * α.1 n) = α.1 n := by ring
    rw [hsimp, mul_zero] at hmul
    exact hmul
  · funext n
    have e := congrArg (fun f => f n) h2
    simp only [serSmul, serAdd, serZero, zero_add] at e
    have hmul : (2 : ℚ) * ((1 / 2 : ℚ) * α.2 n) = (2 : ℚ) * 0 := congrArg (fun x => (2 : ℚ) * x) e
    have hsimp : (2 : ℚ) * ((1 / 2 : ℚ) * α.2 n) = α.2 n := by ring
    rw [hsimp, mul_zero] at hmul
    exact hmul

/-! ### Part (5): Genuine non-Lie Jacobiator on ∂_x, x∂_x, x dx -/

private lemma serDeriv_one : serDeriv serOne = serZero := by
  funext n; unfold serDeriv serOne serZero; simp

private lemma serDeriv_X : serDeriv serX = serOne := by
  funext n
  unfold serDeriv serX serOne
  cases n with
  | zero => simp
  | succ m => simp

private lemma serMul_X_X : serMul serX serX = fun n => if n = 2 then 1 else 0 := by
  funext n
  unfold serMul serX
  cases n with
  | zero => simp [sumUpTo]
  | succ m =>
      cases m with
      | zero => simp [sumUpTo]
      | succ r =>
          cases r with
          | zero => simp [sumUpTo]
          | succ s =>
              have hne : s + 3 ≠ 2 := by omega
              rw [if_neg hne]
              rw [sumUpTo_shift]
              simp only [Nat.zero_ne_one, ↓reduceIte, zero_mul, zero_add]
              rw [sumUpTo_shift]
              have hne2 : s + 3 - 1 ≠ 1 := by omega
              simp only [↓reduceIte, one_mul, hne2, zero_add]
              have hrest : ∀ k, sumUpTo k (fun j =>
                  (if j + 2 = 1 then (1 : ℚ) else 0) * (if s + 3 - (j + 2) = 1 then 1 else 0)) = 0 := by
                intro k
                induction k with
                | zero => simp [sumUpTo]
                | succ t ih =>
                    have hne3 : t + 1 + 2 ≠ 1 := by omega
                    simp only [sumUpTo, hne3, ↓reduceIte, zero_mul, add_zero]
                    exact ih
              exact hrest (s + 1)

private lemma serDeriv_X2 : serDeriv (serMul serX serX) = serSmul 2 serX := by
  rw [serMul_X_X]
  funext n
  unfold serDeriv serSmul serX
  cases n with
  | zero => simp
  | succ m =>
      cases m with
      | zero =>
          simp only [↓reduceIte, mul_one]
          ring
      | succ r =>
          have hne : r + 3 ≠ 2 := by omega
          simp [hne]

private lemma part5_nonlie :
    let α₁ : (ℕ → ℚ) × (ℕ → ℚ) := (serOne, serZero)
    let α₂ : (ℕ → ℚ) × (ℕ → ℚ) := (serX, serZero)
    let α₃ : (ℕ → ℚ) × (ℕ → ℚ) := (serZero, serX)
    nijenhuisT α₁ α₂ α₃ = serSmul (1 / 4) serX ∧
    (secAdd (secAdd (courant (courant α₁ α₂) α₃) (courant (courant α₂ α₃) α₁))
            (courant (courant α₃ α₁) α₂)).2 0 = 1 / 4 ∧
    secAdd (secAdd (courant (courant α₁ α₂) α₃) (courant (courant α₂ α₃) α₁))
           (courant (courant α₃ α₁) α₂) ≠ (serZero, serZero) := by
  dsimp only
  let α₁ : (ℕ → ℚ) × (ℕ → ℚ) := (serOne, serZero)
  let α₂ : (ℕ → ℚ) × (ℕ → ℚ) := (serX, serZero)
  let α₃ : (ℕ → ℚ) × (ℕ → ℚ) := (serZero, serX)
  have h12 : courant α₁ α₂ = (serOne, serZero) := by
    apply Prod.ext
    · change serSmul (1 / 2) (serSub (serSub (serMul serOne (serDeriv serX)) (serMul serX (serDeriv serOne)))
                                     (serSub (serMul serX (serDeriv serOne)) (serMul serOne (serDeriv serX)))) = serOne
      rw [serDeriv_X, serDeriv_one, serMul_one, serMul_zero]
      funext n; unfold serSmul serSub serZero; ring
    · change serSmul (1 / 2) (serSub (serDeriv (serMul serOne serZero)) (serDeriv (serMul serX serZero))) = serZero
      rw [serMul_zero, serMul_zero]
      funext n; unfold serSmul serSub serDeriv serZero; ring
  have h23 : courant α₂ α₃ = (serZero, serX) := by
    apply Prod.ext
    · change serSmul (1 / 2) (serSub (serSub (serMul serX (serDeriv serZero)) (serMul serZero (serDeriv serX)))
                                     (serSub (serMul serZero (serDeriv serX)) (serMul serX (serDeriv serZero)))) = serZero
      rw [zero_serMul]
      have hdz : serDeriv serZero = serZero := by funext n; unfold serDeriv serZero; ring
      rw [hdz, serMul_zero]
      funext n; unfold serSmul serSub serZero; ring
    · change serSmul (1 / 2) (serSub (serDeriv (serMul serX serX)) (serDeriv (serMul serZero serZero))) = serX
      rw [serDeriv_X2, serMul_zero]
      have hdz : serDeriv serZero = serZero := by funext n; unfold serDeriv serZero; ring
      rw [hdz]
      funext n; unfold serSmul serSub serZero; ring
  have h31 : courant α₃ α₁ = (serZero, serSmul (-1 / 2) serOne) := by
    apply Prod.ext
    · change serSmul (1 / 2) (serSub (serSub (serMul serZero (serDeriv serOne)) (serMul serOne (serDeriv serZero)))
                                     (serSub (serMul serOne (serDeriv serZero)) (serMul serZero (serDeriv serOne)))) = serZero
      rw [zero_serMul]
      have hdz : serDeriv serZero = serZero := by funext n; unfold serDeriv serZero; ring
      rw [hdz, serMul_zero]
      funext n; unfold serSmul serSub serZero; ring
    · change serSmul (1 / 2) (serSub (serDeriv (serMul serZero serZero)) (serDeriv (serMul serOne serX))) =
        serSmul (-1 / 2) serOne
      rw [serMul_zero, one_serMul, serDeriv_X]
      have hdz : serDeriv serZero = serZero := by funext n; unfold serDeriv serZero; ring
      rw [hdz]
      funext n; unfold serSmul serSub serZero; ring
  have hT : nijenhuisT α₁ α₂ α₃ = serSmul (1 / 4) serX := by
    unfold nijenhuisT
    rw [h12, h23, h31]
    unfold pair
    dsimp only [α₁, α₂, α₃]
    rw [one_serMul, zero_serMul, serMul_smul_right, serMul_one]
    funext n
    unfold serSmul serAdd serZero
    ring
  have hJ : secAdd (secAdd (courant (courant α₁ α₂) α₃) (courant (courant α₂ α₃) α₁))
                   (courant (courant α₃ α₁) α₂) = diffD (serSmul (1 / 4) serX) := by
    rw [part3_CA1 α₁ α₂ α₃, hT]
  have hval : (secAdd (secAdd (courant (courant α₁ α₂) α₃) (courant (courant α₂ α₃) α₁))
                      (courant (courant α₃ α₁) α₂)).2 0 = 1 / 4 := by
    rw [hJ]
    change serDeriv (serSmul (1 / 4) serX) 0 = 1 / 4
    rw [serDeriv_smul, serDeriv_X]
    unfold serSmul serOne
    simp
  refine ⟨hT, hval, ?_⟩
  intro hzero
  have h0 : (secAdd (secAdd (courant (courant α₁ α₂) α₃) (courant (courant α₂ α₃) α₁))
                    (courant (courant α₃ α₁) α₂)).2 0 = 0 := by
    rw [hzero]; rfl
  rw [hval] at h0
  have h1 : (4 : ℚ) * (1 / 4) = (4 : ℚ) * 0 := congrArg (fun x => (4 : ℚ) * x) h0
  have h2 : (4 : ℚ) * (1 / 4) = 1 := by ring
  rw [h2, mul_zero] at h1
  exact (by decide : (1 : ℚ) ≠ 0) h1

/-! ### Part (6): Universal 1/3 Jacobiator theorem on ℚⁿ -/

private lemma part6_universal :
    ∀ (n : ℕ) (dorf symm : (Fin n → ℚ) → (Fin n → ℚ) → (Fin n → ℚ)),
      (∀ u v w, dorf u (vecAdd v w) = vecAdd (dorf u v) (dorf u w)) →
      (∀ u v w, dorf (vecAdd u v) w = vecAdd (dorf u w) (dorf v w)) →
      (∀ c u v, dorf u (vecSmul c v) = vecSmul c (dorf u v)) →
      (∀ c u v, dorf (vecSmul c u) v = vecSmul c (dorf u v)) →
      (∀ u v w, dorf u (dorf v w) = vecAdd (dorf (dorf u v) w) (dorf v (dorf u w))) →
      (∀ u v, vecAdd (dorf u v) (dorf v u) = vecSmul 2 (symm u v)) →
      (∀ u v w, dorf (symm u v) w = fun _ => 0) →
      let br : (Fin n → ℚ) → (Fin n → ℚ) → (Fin n → ℚ) :=
        fun u v => vecSmul (1 / 2) (vecSub (dorf u v) (dorf v u))
      ∀ u v w : Fin n → ℚ,
        vecAdd (vecAdd (br (br u v) w) (br (br v w) u)) (br (br w u) v) =
          vecSmul (1 / 3) (vecAdd (vecAdd (symm (br u v) w) (symm (br v w) u)) (symm (br w u) v)) := by
  intro n dorf symm haddR haddL hsmulR hsmulL hleib hsymm hDzero br u v w
  have hsubR : ∀ a b c, dorf a (vecSub b c) = vecSub (dorf a b) (dorf a c) := by
    intro a b c
    have h : vecSub b c = vecAdd b (vecSmul (-1) c) := by
      funext i; unfold vecSub vecAdd vecSmul; ring
    rw [h, haddR, hsmulR]
    funext i; unfold vecSub vecAdd vecSmul; ring
  have hdict : ∀ a b, dorf a b = vecAdd (br a b) (symm a b) := by
    intro a b
    funext i
    have hs := congrArg (fun f => f i) (hsymm a b)
    simp only [br, vecAdd, vecSub, vecSmul] at hs ⊢
    have h1 : symm a b i = (1 / 2 : ℚ) * (dorf a b i + dorf b a i) := by
      rw [hs]; ring
    rw [h1]; ring
  have hbr_dorf : ∀ a b c, dorf (br a b) c = dorf (dorf a b) c := by
    intro a b c
    have h1 : dorf (dorf a b) c = vecAdd (dorf (br a b) c) (dorf (symm a b) c) := by
      rw [hdict a b, haddL]
    rw [h1, hDzero]
    funext i; unfold vecAdd; ring
  have hsymm_comm : ∀ a b, symm a b = symm b a := by
    intro a b
    funext i
    have h1 := congrArg (fun f => f i) (hsymm a b)
    have h2 := congrArg (fun f => f i) (hsymm b a)
    simp only [vecAdd, vecSmul] at h1 h2
    have h3 : (2 : ℚ) * symm a b i = (2 : ℚ) * symm b a i := by
      rw [← h1, ← h2]; ring
    have h4 : symm a b i = (1 / 2 : ℚ) * ((2 : ℚ) * symm a b i) := by ring
    have h5 : symm b a i = (1 / 2 : ℚ) * ((2 : ℚ) * symm b a i) := by ring
    rw [h4, h3, ← h5]
  have hd1 : dorf u (br v w) = vecSmul (1 / 2) (vecSub (dorf u (dorf v w)) (dorf u (dorf w v))) := by
    change dorf u (vecSmul (1 / 2) (vecSub (dorf v w) (dorf w v))) = _
    rw [hsmulR, hsubR]
  have hd2 : dorf v (br w u) = vecSmul (1 / 2) (vecSub (dorf v (dorf w u)) (dorf v (dorf u w))) := by
    change dorf v (vecSmul (1 / 2) (vecSub (dorf w u) (dorf u w))) = _
    rw [hsmulR, hsubR]
  have hd3 : dorf w (br u v) = vecSmul (1 / 2) (vecSub (dorf w (dorf u v)) (dorf w (dorf v u))) := by
    change dorf w (vecSmul (1 / 2) (vecSub (dorf u v) (dorf v u))) = _
    rw [hsmulR, hsubR]
  have e1 := hleib u v w
  have e2 := hleib v w u
  have e3 := hleib w u v
  have g1 := hsymm u (br v w)
  have g2 := hsymm v (br w u)
  have g3 := hsymm w (br u v)
  rw [hbr_dorf v w u, hsymm_comm u (br v w)] at g1
  rw [hbr_dorf w u v, hsymm_comm v (br w u)] at g2
  rw [hbr_dorf u v w, hsymm_comm w (br u v)] at g3
  have k1 := hdict (br u v) w
  have k2 := hdict (br v w) u
  have k3 := hdict (br w u) v
  rw [hbr_dorf u v w] at k1
  rw [hbr_dorf v w u] at k2
  rw [hbr_dorf w u v] at k3
  funext i
  have e1i := congrArg (fun f => f i) e1
  have e2i := congrArg (fun f => f i) e2
  have e3i := congrArg (fun f => f i) e3
  have d1i := congrArg (fun f => f i) hd1
  have d2i := congrArg (fun f => f i) hd2
  have d3i := congrArg (fun f => f i) hd3
  have g1i := congrArg (fun f => f i) g1
  have g2i := congrArg (fun f => f i) g2
  have g3i := congrArg (fun f => f i) g3
  have k1i := congrArg (fun f => f i) k1
  have k2i := congrArg (fun f => f i) k2
  have k3i := congrArg (fun f => f i) k3
  simp only [vecAdd, vecSub, vecSmul] at e1i e2i e3i d1i d2i d3i g1i g2i g3i k1i k2i k3i ⊢
  have h3sum : 3 * (dorf (dorf u v) w i + dorf (dorf v w) u i + dorf (dorf w u) v i) =
      4 * (symm (br u v) w i + symm (br v w) u i + symm (br w u) v i) := by
    calc 3 * (dorf (dorf u v) w i + dorf (dorf v w) u i + dorf (dorf w u) v i)
        = 2 * ((dorf u (br v w) i + dorf (dorf v w) u i) +
               (dorf v (br w u) i + dorf (dorf w u) v i) +
               (dorf w (br u v) i + dorf (dorf u v) w i)) := by
            rw [d1i, d2i, d3i, e1i, e2i, e3i]; ring
      _ = 4 * (symm (br u v) w i + symm (br v w) u i + symm (br w u) v i) := by
            rw [g1i, g2i, g3i]; ring
  have hbr_sum : br (br u v) w i + br (br v w) u i + br (br w u) v i =
      (dorf (dorf u v) w i + dorf (dorf v w) u i + dorf (dorf w u) v i) -
      (symm (br u v) w i + symm (br v w) u i + symm (br w u) v i) := by
    rw [k1i, k2i, k3i]; ring
  rw [hbr_sum]
  calc (dorf (dorf u v) w i + dorf (dorf v w) u i + dorf (dorf w u) v i) -
       (symm (br u v) w i + symm (br v w) u i + symm (br w u) v i)
      = (1 / 3 : ℚ) * (3 * (dorf (dorf u v) w i + dorf (dorf v w) u i + dorf (dorf w u) v i)) -
        (symm (br u v) w i + symm (br v w) u i + symm (br w u) v i) := by ring
    _ = (1 / 3 : ℚ) * (symm (br u v) w i + symm (br v w) u i + symm (br w u) v i) := by
        rw [h3sum]; ring

end OMA.S_mo_417079

theorem OMA.solution : type_of% @OMA.S_mo_417079.main :=
  ⟨OMA.S_mo_417079.part1_dict,
   OMA.S_mo_417079.part1_D_from_pair,
   OMA.S_mo_417079.part2_leibniz,
   OMA.S_mo_417079.part2_metric,
   OMA.S_mo_417079.part3_CA1,
   OMA.S_mo_417079.part3_CA2,
   OMA.S_mo_417079.part3_CA3,
   OMA.S_mo_417079.part3_CA4,
   OMA.S_mo_417079.part3_CA5,
   OMA.S_mo_417079.part4_nondeg,
   OMA.S_mo_417079.part5_nonlie,
   OMA.S_mo_417079.part6_universal⟩
