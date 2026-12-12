import OMAStatements.S_mo_264451
import Mathlib

/-!
The ring data becomes a `CommRing` and the inner product space a `Module`
(`CommRing.ofMinimalAxioms`, `Module.ofMinimalAxioms`); `2` is invertible through `half`.
The reflection is `v ↦ 2 g(v,X) X - v`; its algebraic properties are `module` /
`linear_combination` computations. A tensor invariant under the reflection and with an odd number
of arguments orthogonal to `X` equals its own negative, hence vanishes. The examples on the
three-dimensional model are the curvature tensors `h(u,z)h(v,w) - h(u,w)h(v,z)` of the diagonal
forms `h` with weights `(0,0,0)`, `(1,1,1)` and `(0,1,1)`.
-/

open OMA.S_mo_264451 in
theorem OMA.solution : type_of% @OMA.S_mo_264451.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K V R E X hX
    let _ : Add K := ⟨R.add⟩
    let _ : Mul K := ⟨R.mul⟩
    let _ : Neg K := ⟨R.neg⟩
    let _ : Zero K := ⟨R.zero⟩
    let _ : One K := ⟨R.one⟩
    let _ : CommRing K := CommRing.ofMinimalAxioms R.add_assoc R.zero_add
      (fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a)) R.mul_assoc R.mul_comm R.one_mul
      R.left_distrib
    let _ : Add V := ⟨E.add⟩
    let _ : Neg V := ⟨E.neg⟩
    let _ : Zero V := ⟨E.zero⟩
    let _ : AddCommGroup V := { AddGroup.ofLeftAxioms E.add_assoc E.zero_add
      (fun v => (E.add_comm (E.neg v) v).trans (E.add_neg v)) with add_comm := E.add_comm }
    let _ : SMul K V := ⟨E.smul⟩
    let _ : Module K V := Module.ofMinimalAxioms E.smul_add E.add_smul E.smul_mul E.smul_one
    have hh : ((1 : K) + 1) * R.half = 1 := R.two_mul_half
    have hX' : E.g X X = 1 := hX
    have hVneg : ∀ v : V, E.neg v = -v := fun _ => rfl
    have hVadd : ∀ u v : V, E.add u v = u + v := fun _ _ => rfl
    have hVsm : ∀ (a : K) (v : V), E.smul a v = a • v := fun _ _ => rfl
    have href : ∀ v, reflect E X v = ((1 + 1) * E.g v X) • X + -v := fun _ => rfl
    let gl : V → V →ₗ[K] K := fun w =>
      ⟨⟨fun u => E.g u w, fun u v => E.g_add_left u v w⟩, fun a u => E.g_smul_left a u w⟩
    have hgadd : ∀ u v w : V, E.g (u + v) w = E.g u w + E.g v w := E.g_add_left
    have hgsm : ∀ (a : K) (u w : V), E.g (a • u) w = a * E.g u w := E.g_smul_left
    have hgneg : ∀ u w : V, E.g (-u) w = -E.g u w := fun u w => (gl w).map_neg u
    have hgzero : ∀ w : V, E.g 0 w = 0 := fun w => (gl w).map_zero
    have hgadd2 : ∀ u v w : V, E.g w (u + v) = E.g w u + E.g w v := by
      intro u v w
      rw [E.g_symm w (u + v), hgadd, E.g_symm u w, E.g_symm v w]
    have hgsm2 : ∀ (a : K) (u w : V), E.g w (a • u) = a * E.g w u := by
      intro a u w
      rw [E.g_symm w (a • u), hgsm, E.g_symm u w]
    have hgneg2 : ∀ u w : V, E.g w (-u) = -E.g w u := by
      intro u w
      rw [E.g_symm w (-u), hgneg, E.g_symm u w]
    have hcancel2 : ∀ w : V, ((1 : K) + 1) • w = 0 → w = 0 := by
      intro w h
      calc w = (R.half * ((1 : K) + 1)) • w := by rw [mul_comm, hh, one_smul]
        _ = 0 := by rw [mul_smul, h, smul_zero]
    have hperp : ∀ Y, E.g Y X = 0 → reflect E X Y = -Y := fun Y h => by
      rw [href, h]
      module
    have hfix : reflect E X X = X := by
      rw [href, hX']
      module
    refine ⟨hfix, fun Y hY => hperp Y hY, fun u v => ?_, fun a v => ?_, fun v => ?_,
      fun u v => ?_, fun v => ?_, fun v => ?_⟩
    · rw [hVadd, hVadd, href, href, href, hgadd]
      module
    · rw [hVsm, hVsm, href, href, hgsm]
      module
    · rw [href, href, hgadd, hgsm, hgneg, hX']
      module
    · simp only [href, hgadd, hgsm, hgneg, hgadd2, hgsm2, hgneg2, hX']
      linear_combination (-(1 + 1) * E.g u X) * E.g_symm X v
    · rw [href, hVsm]
      constructor
      · intro h
        exact (sub_eq_zero.mp (hcancel2 (E.g v X • X - v)
          (by linear_combination (norm := module) h))).symm
      · intro h
        linear_combination (norm := module) (-(1 + 1 : K)) • h
    · rw [href, hVneg]
      constructor
      · intro h
        have h1 : ((1 + 1) * E.g v X) • X = (0 : V) := by
          linear_combination (norm := module) h
        have h2 := congrArg (fun w => E.g w X) h1
        simp only [hgsm, hX', hgzero] at h2
        show E.g v X = 0
        linear_combination R.half * h2 - E.g v X * hh
      · intro h
        have h' : E.g v X = 0 := h
        rw [h']
        module
  · intro K V R E X hX
    let _ : Add K := ⟨R.add⟩
    let _ : Mul K := ⟨R.mul⟩
    let _ : Neg K := ⟨R.neg⟩
    let _ : Zero K := ⟨R.zero⟩
    let _ : One K := ⟨R.one⟩
    let _ : CommRing K := CommRing.ofMinimalAxioms R.add_assoc R.zero_add
      (fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a)) R.mul_assoc R.mul_comm R.one_mul
      R.left_distrib
    let _ : Add V := ⟨E.add⟩
    let _ : Neg V := ⟨E.neg⟩
    let _ : Zero V := ⟨E.zero⟩
    let _ : AddCommGroup V := { AddGroup.ofLeftAxioms E.add_assoc E.zero_add
      (fun v => (E.add_comm (E.neg v) v).trans (E.add_neg v)) with add_comm := E.add_comm }
    let _ : SMul K V := ⟨E.smul⟩
    let _ : Module K V := Module.ofMinimalAxioms E.smul_add E.add_smul E.smul_mul E.smul_one
    have hh : ((1 : K) + 1) * R.half = 1 := R.two_mul_half
    have hX' : E.g X X = 1 := hX
    have href : ∀ v, reflect E X v = ((1 + 1) * E.g v X) • X + -v := fun _ => rfl
    have hperp : ∀ Y, E.g Y X = 0 → reflect E X Y = -Y := fun Y h => by
      rw [href, h]
      module
    have hfix : reflect E X X = X := by
      rw [href, hX']
      module
    have hK2 : ∀ a : K, a = -a → a = 0 := fun a h => by
      linear_combination R.half * h - a * hh
    have hksum : ∀ (m : ℕ) (f : Fin m → K), (∀ i, f i = R.zero) → ksum R f = R.zero := by
      intro m
      induction m with
      | zero => intro f _; rfl
      | succ m ih =>
        intro f hf
        show R.add (ksum R (fun i => f i.castSucc)) (f (Fin.last m)) = R.zero
        rw [ih _ (fun i => hf _), hf]
        exact R.zero_add R.zero
    refine ⟨fun Rm hinv => ⟨fun Y1 Y2 Y3 h1 h2 h3 => ?_, fun n e he0 hpe Y hY => ?_⟩,
      fun DR hinv Y0 Y1 Y2 Y3 Y4 h0 h1 h2 h3 h4 => ?_⟩
    · have n1 : ∀ u v w z, Rm.eval (-u) v w z = -Rm.eval u v w z := Rm.neg_1
      have n2 : ∀ u v w z, Rm.eval u (-v) w z = -Rm.eval u v w z := Rm.neg_2
      have n3 : ∀ u v w z, Rm.eval u v (-w) z = -Rm.eval u v w z := Rm.neg_3
      have n4 : ∀ u v w z, Rm.eval u v w (-z) = -Rm.eval u v w z := Rm.neg_4
      refine ⟨hK2 _ ?_, hK2 _ ?_, hK2 _ ?_, hK2 _ ?_⟩
      · have h := hinv Y1 Y2 Y3 X
        rw [hperp Y1 h1, hperp Y2 h2, hperp Y3 h3, hfix, n1, n2, n3] at h
        linear_combination -h
      · have h := hinv Y1 Y2 X Y3
        rw [hperp Y1 h1, hperp Y2 h2, hperp Y3 h3, hfix, n1, n2, n4] at h
        linear_combination -h
      · have h := hinv Y1 X Y2 Y3
        rw [hperp Y1 h1, hperp Y2 h2, hperp Y3 h3, hfix, n1, n3, n4] at h
        linear_combination -h
      · have h := hinv X Y1 Y2 Y3
        rw [hperp Y1 h1, hperp Y2 h2, hperp Y3 h3, hfix, n2, n3, n4] at h
        linear_combination -h
    · have n1 : ∀ u v w z, Rm.eval (-u) v w z = -Rm.eval u v w z := Rm.neg_1
      have n3 : ∀ u v w z, Rm.eval u v (-w) z = -Rm.eval u v w z := Rm.neg_3
      have n4 : ∀ u v w z, Rm.eval u v w (-z) = -Rm.eval u v w z := Rm.neg_4
      show ksum R (fun i => Rm.eval (e i) X Y (e i)) = R.zero
      apply hksum
      intro i
      show Rm.eval (e i) X Y (e i) = R.zero
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, Nat.succ_pos n⟩ := Fin.ext hi
        rw [hi0, he0]
        exact hK2 _ (Rm.skew_12 X X Y X)
      · obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = j.succ :=
          ⟨⟨i.val - 1, by have := i.isLt; omega⟩,
            Fin.ext (show i.val = i.val - 1 + 1 by omega)⟩
        have h := hinv (e j.succ) X Y (e j.succ)
        rw [hperp (e j.succ) (hpe j), hfix, hperp Y hY, n1, n3, n4] at h
        exact hK2 _ (by linear_combination -h)
    · have d1 : ∀ a u v w z, DR.eval (-a) u v w z = -DR.eval a u v w z := DR.neg_1
      have d2 : ∀ a u v w z, DR.eval a (-u) v w z = -DR.eval a u v w z := DR.neg_2
      have d3 : ∀ a u v w z, DR.eval a u (-v) w z = -DR.eval a u v w z := DR.neg_3
      have d4 : ∀ a u v w z, DR.eval a u v (-w) z = -DR.eval a u v w z := DR.neg_4
      have d5 : ∀ a u v w z, DR.eval a u v w (-z) = -DR.eval a u v w z := DR.neg_5
      refine ⟨hK2 _ ?_, hK2 _ ?_, hK2 _ ?_⟩
      · have h := hinv Y0 Y1 Y2 Y3 Y4
        rw [hperp Y0 h0, hperp Y1 h1, hperp Y2 h2, hperp Y3 h3, hperp Y4 h4,
          d1, d2, d3, d4, d5] at h
        linear_combination -h
      · have h := hinv X Y1 Y2 Y3 X
        rw [hfix, hperp Y1 h1, hperp Y2 h2, hperp Y3 h3, d2, d3, d4] at h
        linear_combination -h
      · have h := hinv Y0 Y1 X X Y2
        rw [hperp Y0 h0, hperp Y1 h1, hfix, hperp Y2 h2, d1, d2, d5] at h
        linear_combination -h
  · intro K V R E X n _ hfn hpn
    let _ : Add K := ⟨R.add⟩
    let _ : Mul K := ⟨R.mul⟩
    let _ : Neg K := ⟨R.neg⟩
    let _ : Zero K := ⟨R.zero⟩
    let _ : One K := ⟨R.one⟩
    let _ : CommRing K := CommRing.ofMinimalAxioms R.add_assoc R.zero_add
      (fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a)) R.mul_assoc R.mul_comm R.one_mul
      R.left_distrib
    let _ : Add V := ⟨E.add⟩
    let _ : Neg V := ⟨E.neg⟩
    let _ : Zero V := ⟨E.zero⟩
    let _ : AddCommGroup V := { AddGroup.ofLeftAxioms E.add_assoc E.zero_add
      (fun v => (E.add_comm (E.neg v) v).trans (E.add_neg v)) with add_comm := E.add_comm }
    let _ : SMul K V := ⟨E.smul⟩
    let _ : Module K V := Module.ofMinimalAxioms E.smul_add E.add_smul E.smul_mul E.smul_one
    have hh : ((1 : K) + 1) * R.half = 1 := R.two_mul_half
    have href : ∀ v, reflect E X v = ((1 + 1) * E.g v X) • X + -v := fun _ => rfl
    have hpn' : E.g n X = 0 := hpn
    rw [href, hpn'] at hfn
    have h2 : ((1 : K) + 1) • n = 0 := by linear_combination (norm := module) -hfn
    show n = 0
    calc n = (R.half * ((1 : K) + 1)) • n := by rw [mul_comm, hh, one_smul]
      _ = R.half • (((1 : K) + 1) • n) := by rw [mul_smul]
      _ = 0 := by rw [h2, smul_zero]
  · intro K R hne
    let _ : Add K := ⟨R.add⟩
    let _ : Mul K := ⟨R.mul⟩
    let _ : Neg K := ⟨R.neg⟩
    let _ : Zero K := ⟨R.zero⟩
    let _ : One K := ⟨R.one⟩
    let _ : CommRing K := CommRing.ofMinimalAxioms R.add_assoc R.zero_add
      (fun a => (R.add_comm (R.neg a) a).trans (R.add_neg a)) R.mul_assoc R.mul_comm R.one_mul
      R.left_distrib
    have hRadd : ∀ a b : K, R.add a b = a + b := fun _ _ => rfl
    have hRmul : ∀ a b : K, R.mul a b = a * b := fun _ _ => rfl
    have hRneg : ∀ a : K, R.neg a = -a := fun _ => rfl
    have hRzero : R.zero = 0 := rfl
    have hRone : R.one = 1 := rfl
    let hf : K → K → K → Vec3 K → Vec3 K → K := fun a b c u v =>
      a * u.x * v.x + b * u.y * v.y + c * u.z * v.z
    let mk : K → K → K → AlgCurvature (vec3Space R) := fun a b c =>
      { eval := fun u v w z => hf a b c u z * hf a b c v w - hf a b c u w * hf a b c v z
        neg_1 := by intro u v w z; simp only [hf, vec3Space, hRneg]; ring
        neg_2 := by intro u v w z; simp only [hf, vec3Space, hRneg]; ring
        neg_3 := by intro u v w z; simp only [hf, vec3Space, hRneg]; ring
        neg_4 := by intro u v w z; simp only [hf, vec3Space, hRneg]; ring
        skew_12 := by intro u v w z; simp only [hf, hRneg]; ring
        skew_34 := by intro u v w z; simp only [hf, hRneg]; ring
        pair_symm := by intro u v w z; simp only [hf]; ring
        bianchi := by intro u v w z; simp only [hf, hRadd, hRzero]; ring }
    have hinvF : ∀ a b c, CurvInv (reflect (vec3Space R) (vec3E0 R)) (mk a b c) := by
      intro a b c u v w z
      simp only [mk, hf, reflect, vsub, vec3Space, vec3E0, hRadd, hRmul, hRneg, hRzero, hRone]
      ring
    have v00 : (mk 0 0 0).eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.zero := by
      simp only [mk, hf, vec3E0, vec3E1, hRzero, hRone]
      ring
    have v01 : (mk 0 0 0).eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.zero := by
      simp only [mk, hf, vec3E1, vec3E2, hRzero, hRone]
      ring
    have v10 : (mk 1 1 1).eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.one := by
      simp only [mk, hf, vec3E0, vec3E1, hRzero, hRone]
      ring
    have v11 : (mk 1 1 1).eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.one := by
      simp only [mk, hf, vec3E1, vec3E2, hRzero, hRone]
      ring
    have vP0 : (mk 0 1 1).eval (vec3E0 R) (vec3E1 R) (vec3E1 R) (vec3E0 R) = R.zero := by
      simp only [mk, hf, vec3E0, vec3E1, hRzero, hRone]
      ring
    have vP1 : (mk 0 1 1).eval (vec3E1 R) (vec3E2 R) (vec3E2 R) (vec3E1 R) = R.one := by
      simp only [mk, hf, vec3E1, vec3E2, hRzero, hRone]
      ring
    refine ⟨mk 0 0 0, mk 1 1 1, mk 0 1 1, hinvF 0 0 0, hinvF 1 1 1, hinvF 0 1 1, v00, v01, v10,
      v11, vP0, vP1, fun h => hne ?_, fun h => hne ?_, fun h => hne ?_⟩
    · rw [← v10, ← h]
      exact v00
    · rw [← vP1, ← h]
      exact v01
    · rw [← v10, h]
      exact vP0
