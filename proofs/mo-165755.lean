import OMAStatements.S_mo_165755
import Mathlib

/-!
Part 1 is proved by splitting the updated coordinate into the last one and the others, using that
`stabMap T` updates the last coordinate in place and acts through `T` on the first `k` ones.
Parts 2 and 3 build local Mathlib instances (`CommRing K`, `AddCommGroup M`, `Module K M`),
rewrite the custom sums `msum` as `Finset` sums, and reindex sums over the finite group by left and
right translations (explicit equivalences of `Fin n`). Part 4 is an entrywise computation.
-/

open OMA.S_mo_165755 in
theorem OMA.solution : type_of% @OMA.S_mo_165755.main := by
  have P2 : ∀ (K M : Type) (R : CommRingData K) (Mod : ModData R M)
      (n : Nat) (G : FinGrp n) (A : RightModAction Mod G)
      (φ : CharData R G) (invN : K),
      R.mul invN (natK R n) = R.one →
      (∀ x, IsCharInv A φ (reynolds Mod G A φ invN x)) ∧
      (∀ x, IsCharInv A φ x → reynolds Mod G A φ invN x = x) ∧
      (∀ x, reynolds Mod G A φ invN (reynolds Mod G A φ invN x) = reynolds Mod G A φ invN x) ∧
      (∀ x y, reynolds Mod G A φ invN (Mod.add x y) =
        Mod.add (reynolds Mod G A φ invN x) (reynolds Mod G A φ invN y)) ∧
      (∀ c x, reynolds Mod G A φ invN (Mod.smul c x) =
        Mod.smul c (reynolds Mod G A φ invN x)) ∧
      (∀ x g, reynolds Mod G A φ invN (A.act x g) =
        Mod.smul (φ.val g) (reynolds Mod G A φ invN x)) ∧
      (∀ (ψ : CharData R G) (g₀ : Fin n) (dinv : K),
        R.mul dinv (R.add (φ.val g₀) (R.neg (ψ.val g₀))) = R.one →
        ∀ x, reynolds Mod G A φ invN (reynolds Mod G A ψ invN x) = Mod.zero) := by
    intro K M R Mod n G A φ invN hN
    let _ : CommRing K := @CommRing.ofMinimalAxioms K ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
      R.add_assoc R.zero_add (fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a))
      R.mul_assoc R.mul_comm R.one_mul R.left_distrib
    let _ : AddCommGroup M :=
      { @AddGroup.ofLeftAxioms M ⟨Mod.add⟩ ⟨Mod.neg⟩ ⟨Mod.zero⟩ Mod.add_assoc Mod.zero_add
          (fun a => (Mod.add_comm (Mod.neg a) a).trans (Mod.add_neg a)) with
        add_comm := Mod.add_comm }
    let _ : Module K M := @Module.ofMinimalAxioms K M _ _ ⟨Mod.smul⟩ Mod.smul_add Mod.add_smul
      Mod.smul_mul Mod.smul_one
    have hmsum : ∀ (m : ℕ) (g : Fin m → M), msum Mod g = ∑ i, g i := by
      intro m
      induction m with
      | zero => intro g; rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
      | succ m ih => intro g; rw [Fin.sum_univ_castSucc, ← ih (fun i => g i.castSucc)]; rfl
    have hnat : ∀ (m : ℕ) (x : M), ∑ _i : Fin m, x = natK R m • x := by
      intro m x
      induction m with
      | zero => rw [Finset.univ_eq_empty, Finset.sum_empty]; exact (zero_smul K x).symm
      | succ m ih =>
        rw [Fin.sum_univ_castSucc, ih]
        show natK R m • x + x = (natK R m + 1) • x
        rw [add_smul, one_smul]
    have hN' : invN * natK R n = 1 := hN
    have hinvmul : ∀ a b, G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
      intro a b
      have key : G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a)) = G.one := by
        rw [G.mul_assoc, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv]
      calc G.inv (G.mul a b) = G.mul (G.inv (G.mul a b)) G.one := (G.mul_one _).symm
        _ = G.mul (G.inv (G.mul a b)) (G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a))) := by
          rw [key]
        _ = G.mul (G.mul (G.inv (G.mul a b)) (G.mul a b)) (G.mul (G.inv b) (G.inv a)) :=
          (G.mul_assoc _ _ _).symm
        _ = G.mul (G.inv b) (G.inv a) := by rw [G.inv_mul, G.one_mul]
    have hinvinv : ∀ a, G.inv (G.inv a) = a := by
      intro a
      calc G.inv (G.inv a) = G.mul (G.inv (G.inv a)) G.one := (G.mul_one _).symm
        _ = G.mul (G.inv (G.inv a)) (G.mul (G.inv a) a) := by rw [G.inv_mul]
        _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) a := (G.mul_assoc _ _ _).symm
        _ = a := by rw [G.inv_mul, G.one_mul]
    let eR : Fin n → (Fin n ≃ Fin n) := fun c =>
      ⟨fun h => G.mul h c, fun h => G.mul h (G.inv c),
        fun h => by
          show G.mul (G.mul h c) (G.inv c) = h
          rw [G.mul_assoc, G.mul_inv, G.mul_one],
        fun h => by
          show G.mul (G.mul h (G.inv c)) c = h
          rw [G.mul_assoc, G.inv_mul, G.mul_one]⟩
    let eL : Fin n → (Fin n ≃ Fin n) := fun c =>
      ⟨fun h => G.mul c h, fun h => G.mul (G.inv c) h,
        fun h => by
          show G.mul (G.inv c) (G.mul c h) = h
          rw [← G.mul_assoc, G.inv_mul, G.one_mul],
        fun h => by
          show G.mul c (G.mul (G.inv c) h) = h
          rw [← G.mul_assoc, G.mul_inv, G.one_mul]⟩
    have hsm : ∀ (c : K) (x : M) (g : Fin n), A.act (c • x) g = c • A.act x g := A.act_smul
    have hadd : ∀ (x y : M) (g : Fin n), A.act (x + y) g = A.act x g + A.act y g := A.act_add
    have hsum_act : ∀ (g : Fin n) (F : Fin n → M), A.act (∑ i, F i) g = ∑ i, A.act (F i) g :=
      fun g F => map_sum (AddMonoidHom.mk' (fun x => A.act x g) (fun x y => hadd x y g)) F _
    have hP : ∀ (χ : CharData R G) (x : M),
        reynolds Mod G A χ invN x = invN • ∑ g, χ.val (G.inv g) • A.act x g := by
      intro χ x
      show invN • msum Mod (fun g => χ.val (G.inv g) • A.act x g) = _
      rw [hmsum]
    have hinv_gen : ∀ (χ : CharData R G) (x : M) (g : Fin n),
        A.act (reynolds Mod G A χ invN x) g = χ.val g • reynolds Mod G A χ invN x := by
      intro χ x g
      have hχm : ∀ a b, χ.val (G.mul a b) = χ.val a * χ.val b := χ.val_mul
      rw [hP χ]
      calc A.act (invN • ∑ h, χ.val (G.inv h) • A.act x h) g
          = invN • ∑ h, χ.val (G.inv h) • A.act x (G.mul h g) := by
            rw [hsm, hsum_act]
            congr 1
            apply Finset.sum_congr rfl
            intro h _
            rw [hsm, A.act_mul]
        _ = invN • ∑ k, χ.val (G.inv (G.mul k (G.inv g))) •
              A.act x (G.mul (G.mul k (G.inv g)) g) := by
            congr 1
            exact (Equiv.sum_comp (eR (G.inv g))
              (fun h => χ.val (G.inv h) • A.act x (G.mul h g))).symm
        _ = invN • ∑ k, χ.val g • (χ.val (G.inv k) • A.act x k) := by
            congr 1
            apply Finset.sum_congr rfl
            intro k _
            rw [G.mul_assoc, G.inv_mul, G.mul_one, hinvmul, hinvinv, hχm, mul_smul]
        _ = χ.val g • (invN • ∑ h, χ.val (G.inv h) • A.act x h) := by
            rw [← Finset.smul_sum]
            exact smul_comm _ _ _
    have hfix : ∀ (χ : CharData R G) (x : M), (∀ g, A.act x g = χ.val g • x) →
        reynolds Mod G A χ invN x = x := by
      intro χ x hx
      have hχinv : ∀ g, χ.val (G.inv g) * χ.val g = 1 := by
        intro g
        have hχm : ∀ a b, χ.val (G.mul a b) = χ.val a * χ.val b := χ.val_mul
        rw [← hχm, G.inv_mul]
        exact χ.val_one
      rw [hP χ]
      calc invN • ∑ g, χ.val (G.inv g) • A.act x g = invN • ∑ _g : Fin n, x := by
            congr 1
            apply Finset.sum_congr rfl
            intro g _
            rw [hx g, ← mul_smul, hχinv, one_smul]
        _ = x := by rw [hnat, ← mul_smul, hN', one_smul]
    refine ⟨fun x => hinv_gen φ x, fun x hx => hfix φ x hx, fun x => hfix φ _ (hinv_gen φ x),
      ?_, ?_, ?_, ?_⟩
    · intro x y
      show reynolds Mod G A φ invN (x + y) = reynolds Mod G A φ invN x + reynolds Mod G A φ invN y
      rw [hP, hP, hP, ← smul_add, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro g _
      rw [hadd, smul_add]
    · intro c x
      show reynolds Mod G A φ invN (c • x) = c • reynolds Mod G A φ invN x
      rw [hP, hP, smul_comm c invN]
      congr 1
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [hsm]
      exact smul_comm _ _ _
    · intro x g
      have hφm : ∀ a b, φ.val (G.mul a b) = φ.val a * φ.val b := φ.val_mul
      show reynolds Mod G A φ invN (A.act x g) = φ.val g • reynolds Mod G A φ invN x
      rw [hP, hP]
      calc invN • ∑ h, φ.val (G.inv h) • A.act (A.act x g) h
          = invN • ∑ h, φ.val (G.inv h) • A.act x (G.mul g h) := by
            congr 1
            apply Finset.sum_congr rfl
            intro h _
            rw [A.act_mul]
        _ = invN • ∑ k, φ.val (G.inv (G.mul (G.inv g) k)) •
              A.act x (G.mul g (G.mul (G.inv g) k)) := by
            congr 1
            exact (Equiv.sum_comp (eL (G.inv g))
              (fun h => φ.val (G.inv h) • A.act x (G.mul g h))).symm
        _ = invN • ∑ k, φ.val g • (φ.val (G.inv k) • A.act x k) := by
            congr 1
            apply Finset.sum_congr rfl
            intro k _
            rw [← G.mul_assoc, G.mul_inv, G.one_mul, hinvmul, hinvinv, hφm, mul_comm, mul_smul]
        _ = φ.val g • (invN • ∑ h, φ.val (G.inv h) • A.act x h) := by
            rw [← Finset.smul_sum]
            exact smul_comm _ _ _
    · intro ψ g₀ dinv hd x
      have hd' : dinv * (φ.val g₀ + -ψ.val g₀) = 1 := hd
      have hφm : ∀ a b, φ.val (G.mul a b) = φ.val a * φ.val b := φ.val_mul
      have hψm : ∀ a b, ψ.val (G.mul a b) = ψ.val a * ψ.val b := ψ.val_mul
      have hy := hinv_gen ψ x
      have hs0 : ∑ g, φ.val (G.inv g) * ψ.val g = 0 := by
        have h1 : (∑ g, φ.val (G.inv g) * ψ.val g) * ψ.val g₀ =
            φ.val g₀ * ∑ g, φ.val (G.inv g) * ψ.val g := by
          calc (∑ g, φ.val (G.inv g) * ψ.val g) * ψ.val g₀
              = ∑ h, φ.val (G.inv h) * ψ.val (G.mul h g₀) := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro h _
                rw [hψm, mul_assoc]
            _ = ∑ k, φ.val (G.inv (G.mul k (G.inv g₀))) *
                  ψ.val (G.mul (G.mul k (G.inv g₀)) g₀) :=
                (Equiv.sum_comp (eR (G.inv g₀))
                  (fun h => φ.val (G.inv h) * ψ.val (G.mul h g₀))).symm
            _ = ∑ k, φ.val g₀ * (φ.val (G.inv k) * ψ.val k) := by
                apply Finset.sum_congr rfl
                intro k _
                rw [G.mul_assoc, G.inv_mul, G.mul_one, hinvmul, hinvinv, hφm, mul_assoc]
            _ = φ.val g₀ * ∑ g, φ.val (G.inv g) * ψ.val g := by rw [Finset.mul_sum]
        calc ∑ g, φ.val (G.inv g) * ψ.val g
            = (dinv * (φ.val g₀ + -ψ.val g₀)) * ∑ g, φ.val (G.inv g) * ψ.val g := by
              rw [hd', one_mul]
          _ = dinv * (φ.val g₀ * ∑ g, φ.val (G.inv g) * ψ.val g -
                (∑ g, φ.val (G.inv g) * ψ.val g) * ψ.val g₀) := by ring
          _ = 0 := by rw [h1, sub_self, mul_zero]
      show reynolds Mod G A φ invN (reynolds Mod G A ψ invN x) = 0
      rw [hP φ]
      have hs : ∑ g, φ.val (G.inv g) • A.act (reynolds Mod G A ψ invN x) g =
          (∑ g, φ.val (G.inv g) * ψ.val g) • reynolds Mod G A ψ invN x := by
        rw [Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro g _
        rw [hy, mul_smul]
      rw [hs, hs0, zero_smul, smul_zero]
  refine ⟨?_, P2, ?_, ?_⟩
  · intro K E R ModE k
    refine ⟨fun α hα => hα, fun T₁ T₂ h1 h2 α hα => h2 _ (h1 α hα), ?_, ?_⟩
    · intro T hT α hα
      have Slast : ∀ (v : Fin (k + 1) → E) (z : E),
          stabMap T (fun j => if j = Fin.last k then z else v j) =
            fun j => if j = Fin.last k then z else stabMap T v j := by
        intro v z
        funext j
        induction j using Fin.lastCases with
        | last => simp [stabMap]
        | cast i => simp [stabMap]
      have Scast : ∀ (v : Fin (k + 1) → E) (i0 : Fin k) (z : E),
          stabMap T (fun j => if j = Fin.castSucc i0 then z else v j) =
            Fin.lastCases (motive := fun _ => E) (v (Fin.last k))
              (T (fun j => if j = i0 then z else v (Fin.castSucc j))) := by
        intro v i0 z
        funext j
        induction j using Fin.lastCases with
        | last => simp [stabMap, (Fin.castSucc_ne_last i0).symm]
        | cast i => simp [stabMap]
      have hβ : ∀ vl : E,
          IsMultilinear ModE k (fun w => α (Fin.lastCases (motive := fun _ => E) vl w)) := by
        intro vl
        have L1 : ∀ (w : Fin k → E) (i1 : Fin k) (z : E),
            Fin.lastCases (motive := fun _ => E) vl (fun j => if j = i1 then z else w j) =
              fun j => if j = Fin.castSucc i1 then z
                else Fin.lastCases (motive := fun _ => E) vl w j := by
          intro w i1 z
          funext j
          induction j using Fin.lastCases with
          | last => simp [(Fin.castSucc_ne_last i1).symm]
          | cast i => simp
        refine ⟨?_, ?_⟩
        · intro w i1 x y
          show α (Fin.lastCases (motive := fun _ => E) vl
              (fun j => if j = i1 then ModE.add x y else w j)) =
            R.add (α (Fin.lastCases (motive := fun _ => E) vl (fun j => if j = i1 then x else w j)))
              (α (Fin.lastCases (motive := fun _ => E) vl (fun j => if j = i1 then y else w j)))
          rw [L1, L1, L1]
          exact hα.1 _ (Fin.castSucc i1) x y
        · intro w i1 a x
          show α (Fin.lastCases (motive := fun _ => E) vl
              (fun j => if j = i1 then ModE.smul a x else w j)) =
            R.mul a (α (Fin.lastCases (motive := fun _ => E) vl
              (fun j => if j = i1 then x else w j)))
          rw [L1, L1]
          exact hα.2 _ (Fin.castSucc i1) a x
      refine ⟨?_, ?_⟩
      · intro v i x y
        show α (stabMap T (fun j => if j = i then ModE.add x y else v j)) =
          R.add (α (stabMap T (fun j => if j = i then x else v j)))
            (α (stabMap T (fun j => if j = i then y else v j)))
        induction i using Fin.lastCases with
        | last =>
          rw [Slast, Slast, Slast]
          exact hα.1 (stabMap T v) (Fin.last k) x y
        | cast i0 =>
          rw [Scast, Scast, Scast]
          exact (hT _ (hβ (v (Fin.last k)))).1 (fun j => v (Fin.castSucc j)) i0 x y
      · intro v i a x
        show α (stabMap T (fun j => if j = i then ModE.smul a x else v j)) =
          R.mul a (α (stabMap T (fun j => if j = i then x else v j)))
        induction i using Fin.lastCases with
        | last =>
          rw [Slast, Slast]
          exact hα.2 (stabMap T v) (Fin.last k) a x
        | cast i0 =>
          rw [Scast, Scast]
          exact (hT _ (hβ (v (Fin.last k)))).2 (fun j => v (Fin.castSucc j)) i0 a x
    · intro T₁ T₂ v
      funext j
      induction j using Fin.lastCases with
      | last => simp [stabMap]
      | cast i => simp [stabMap]
  · intro K M₁ M₂ M₃ R Mod₂ Mod₃ n₂ n₃ G₂ G₃ A₂ A₃ φ₂ φ₃ inv₂ inv₃ half ι D₁ D₂ h2 h3 hhalf
      hDadd hDsmul hι hDeq
    let _ : CommRing K := @CommRing.ofMinimalAxioms K ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
      R.add_assoc R.zero_add (fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a))
      R.mul_assoc R.mul_comm R.one_mul R.left_distrib
    let _ : AddCommGroup M₂ :=
      { @AddGroup.ofLeftAxioms M₂ ⟨Mod₂.add⟩ ⟨Mod₂.neg⟩ ⟨Mod₂.zero⟩ Mod₂.add_assoc Mod₂.zero_add
          (fun a => (Mod₂.add_comm (Mod₂.neg a) a).trans (Mod₂.add_neg a)) with
        add_comm := Mod₂.add_comm }
    let _ : Module K M₂ := @Module.ofMinimalAxioms K M₂ _ _ ⟨Mod₂.smul⟩ Mod₂.smul_add
      Mod₂.add_smul Mod₂.smul_mul Mod₂.smul_one
    let _ : AddCommGroup M₃ :=
      { @AddGroup.ofLeftAxioms M₃ ⟨Mod₃.add⟩ ⟨Mod₃.neg⟩ ⟨Mod₃.zero⟩ Mod₃.add_assoc Mod₃.zero_add
          (fun a => (Mod₃.add_comm (Mod₃.neg a) a).trans (Mod₃.add_neg a)) with
        add_comm := Mod₃.add_comm }
    let _ : Module K M₃ := @Module.ofMinimalAxioms K M₃ _ _ ⟨Mod₃.smul⟩ Mod₃.smul_add
      Mod₃.add_smul Mod₃.smul_mul Mod₃.smul_one
    have hmsum : ∀ (m : ℕ) (g : Fin m → M₂), msum Mod₂ g = ∑ i, g i := by
      intro m
      induction m with
      | zero => intro g; rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
      | succ m ih => intro g; rw [Fin.sum_univ_castSucc, ← ih (fun i => g i.castSucc)]; rfl
    have hnat : ∀ (m : ℕ) (x : M₃), ∑ _i : Fin m, x = natK R m • x := by
      intro m x
      induction m with
      | zero => rw [Finset.univ_eq_empty, Finset.sum_empty]; exact (zero_smul K x).symm
      | succ m ih =>
        rw [Fin.sum_univ_castSucc, ih]
        show natK R m • x + x = (natK R m + 1) • x
        rw [add_smul, one_smul]
    obtain ⟨-, -, -, hA, hS, hG, -⟩ := P2 K M₃ R Mod₃ n₃ G₃ A₃ φ₃ inv₃ h3
    have hP3add : ∀ x y : M₃, reynolds Mod₃ G₃ A₃ φ₃ inv₃ (x + y) =
        reynolds Mod₃ G₃ A₃ φ₃ inv₃ x + reynolds Mod₃ G₃ A₃ φ₃ inv₃ y := hA
    have hP3smul : ∀ (c : K) (x : M₃), reynolds Mod₃ G₃ A₃ φ₃ inv₃ (c • x) =
        c • reynolds Mod₃ G₃ A₃ φ₃ inv₃ x := hS
    have hP3act : ∀ (x : M₃) (g : Fin n₃), reynolds Mod₃ G₃ A₃ φ₃ inv₃ (A₃.act x g) =
        φ₃.val g • reynolds Mod₃ G₃ A₃ φ₃ inv₃ x := hG
    have hP3sum : ∀ F : Fin n₂ → M₃, reynolds Mod₃ G₃ A₃ φ₃ inv₃ (∑ g, F g) =
        ∑ g, reynolds Mod₃ G₃ A₃ φ₃ inv₃ (F g) :=
      fun F => map_sum (AddMonoidHom.mk' (reynolds Mod₃ G₃ A₃ φ₃ inv₃) hP3add) F _
    have hD2smul : ∀ (c : K) (x : M₂), D₂ (c • x) = c • D₂ x := hDsmul
    have hD2sum : ∀ F : Fin n₂ → M₂, D₂ (∑ g, F g) = ∑ g, D₂ (F g) :=
      fun F => map_sum (AddMonoidHom.mk' D₂ hDadd) F _
    have h2' : inv₂ * natK R n₂ = 1 := h2
    have hφ2m : ∀ a b, φ₂.val (G₂.mul a b) = φ₂.val a * φ₂.val b := φ₂.val_mul
    have hφ2inv : ∀ g, φ₂.val (G₂.inv g) * φ₂.val g = 1 := by
      intro g
      rw [← hφ2m, G₂.inv_mul]
      exact φ₂.val_one
    have hQ : ∀ y, reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (reynolds Mod₂ G₂ A₂ φ₂ inv₂ y)) =
        reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ y) := by
      intro y
      have e1 : reynolds Mod₂ G₂ A₂ φ₂ inv₂ y = inv₂ • ∑ g, φ₂.val (G₂.inv g) • A₂.act y g := by
        show inv₂ • msum Mod₂ (fun g => φ₂.val (G₂.inv g) • A₂.act y g) = _
        rw [hmsum]
      rw [e1, hD2smul, hD2sum, hP3smul, hP3sum]
      calc inv₂ • ∑ g, reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (φ₂.val (G₂.inv g) • A₂.act y g))
          = inv₂ • ∑ _g : Fin n₂, reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ y) := by
            congr 1
            apply Finset.sum_congr rfl
            intro g _
            rw [hD2smul, hDeq, hP3smul, hP3act, hι, ← mul_smul, hφ2inv, one_smul]
        _ = reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ y) := by
            rw [hnat, ← mul_smul, h2', one_smul]
    refine ⟨hQ, ?_⟩
    intro τ hτ x hx
    have hτ' : φ₃.val τ = -1 := hτ
    have hhalf' : (1 + 1) * half = 1 := hhalf
    rw [hQ]
    show reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (D₁ x)) = 0
    have hneg : reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (D₁ x)) =
        -reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (D₁ x)) := by
      calc reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (D₁ x))
          = reynolds Mod₃ G₃ A₃ φ₃ inv₃ (A₃.act (D₂ (D₁ x)) τ) := by rw [hx]
        _ = φ₃.val τ • reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (D₁ x)) := hP3act _ _
        _ = -reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (D₁ x)) := by rw [hτ', neg_one_smul]
    calc reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (D₁ x))
        = ((1 + 1) * half) • reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (D₁ x)) := by
          rw [hhalf', one_smul]
      _ = half • (reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (D₁ x)) +
            reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (D₁ x))) := by
          rw [mul_comm, mul_smul, add_smul, one_smul]
      _ = half • (reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (D₁ x)) +
            -reynolds Mod₃ G₃ A₃ φ₃ inv₃ (D₂ (D₁ x))) := by
          rw [← hneg]
      _ = 0 := by rw [add_neg_cancel, smul_zero]
  · intro K R half hh h10
    let _ : CommRing K := @CommRing.ofMinimalAxioms K ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩ ⟨R.one⟩
      R.add_assoc R.zero_add (fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a))
      R.mul_assoc R.mul_comm R.one_mul R.left_distrib
    have hh' : half * (1 + 1) = 1 := hh
    intro P_sgn P_triv hess
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · funext u v
      show half * (0 + 1 * (u * v) + -1 * (v * u)) = 0
      ring
    · funext u v
      show half * (0 + 1 * (u * v) + 1 * (v * u)) = u * v
      linear_combination (u * v) * hh'
    · intro h
      apply h10
      have h' : half * (0 + 1 * (1 * 1) + 1 * (1 * 1)) = (0 : K) := h
      show (1 : K) = 0
      linear_combination h' - hh'
    · intro α
      funext u v
      show half * (0 + 1 * (half * (0 + 1 * α u v + 1 * α v u)) +
        -1 * (half * (0 + 1 * α v u + 1 * α u v))) = 0
      ring
    · intro α
      funext u v
      show half * (0 + 1 * α u v + -1 * α v u) + half * (0 + 1 * α u v + 1 * α v u) = α u v
      linear_combination (α u v) * hh'
