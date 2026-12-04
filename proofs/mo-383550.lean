import OMAStatements.S_mo_383550

open OMA.S_mo_383550

theorem OMA.solution : type_of% @OMA.S_mo_383550.main := by
  classical
  intro V inst g d D hD X hExpr
  have hDpos : 0 < D := hD
  induction hExpr with
  | @input X hd hsum =>
      intro C hC
      refine ⟨(g.dim_mono (g.component_le hC)).trans hd, ?_⟩
      calc
        g.degree C ≤ ∑ A ∈ g.components X, g.degree A :=
          Finset.single_le_sum (f := g.degree) (fun _ _ => Nat.zero_le _) hC
        _ ≤ D := hsum
        _ = D ^ (1 : ℕ) := (pow_one D).symm
        _ ≤ D ^ (2 ^ (d - g.dim C)) :=
          Nat.pow_le_pow_right hDpos (Nat.two_pow_pos _)
  | @inter X Y hX hY ihX ihY =>
      intro C hC
      have hCXY : C ≤ X ⊓ Y := g.component_le hC
      have hCi := g.component_irred hC
      obtain ⟨A, hA, hCA⟩ := g.cover (X := X) hCi (hCXY.trans inf_le_left)
      obtain ⟨B, hB, hCB⟩ := g.cover (X := Y) hCi (hCXY.trans inf_le_right)
      by_cases hEqA : C = A
      · rw [hEqA]
        exact ihX A hA
      by_cases hEqB : C = B
      · rw [hEqB]
        exact ihY B hB
      obtain ⟨hdA, hdegA⟩ := ihX A hA
      have hdegB := (ihY B hB).2
      refine ⟨(g.dim_mono hCA).trans hdA, ?_⟩
      have hAi := g.component_irred hA
      have hBi := g.component_irred hB
      have hCAB : C ∈ g.components (A ⊓ B) := by
        obtain ⟨E, hE, hCE⟩ := g.cover hCi (le_inf hCA hCB)
        have hEAB : E ≤ A ⊓ B := g.component_le hE
        have hEXY : E ≤ X ⊓ Y :=
          hEAB.trans (inf_le_inf (g.component_le hA) (g.component_le hB))
        have hEC : E = C := g.maximal hC (g.component_irred hE) hCE hEXY
        simpa only [hEC] using hE
      have hltA := g.dim_strict hCi hAi (lt_of_le_of_ne hCA hEqA)
      have hltB := g.dim_strict hCi hBi (lt_of_le_of_ne hCB hEqB)
      let k := d - g.dim C - 1
      have hkA : d - g.dim A ≤ k := by
        dsimp [k]
        omega
      have hkB : d - g.dim B ≤ k := by
        dsimp [k]
        omega
      have hk : k + 1 = d - g.dim C := by
        dsimp [k]
        omega
      have hboundA : g.degree A ≤ D ^ (2 ^ k) :=
        hdegA.trans
          (Nat.pow_le_pow_right hDpos (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hkA))
      have hboundB : g.degree B ≤ D ^ (2 ^ k) :=
        hdegB.trans
          (Nat.pow_le_pow_right hDpos (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) hkB))
      calc
        g.degree C ≤ g.degree A * g.degree B := g.bezout hAi hBi hCAB
        _ ≤ D ^ (2 ^ k) * D ^ (2 ^ k) := Nat.mul_le_mul hboundA hboundB
        _ = D ^ (2 ^ (k + 1)) := by rw [Nat.two_pow_succ, pow_add]
        _ = D ^ (2 ^ (d - g.dim C)) := congrArg (fun n : ℕ => D ^ (2 ^ n)) hk
  | @bracket X A hX hA ihX =>
      intro C hC
      have hAC : A = C :=
        g.maximal hC (g.component_irred hA) (g.component_le hC) le_rfl
      rw [← hAC]
      exact ihX A hA
