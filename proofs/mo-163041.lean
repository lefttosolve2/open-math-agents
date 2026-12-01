import OMAStatements.S_mo_163041
import Mathlib

private theorem lift_diff {A E G X : Type} [Group A] [Group E] [Group G] [Group X]
    (S : GroupExtension A E G) (h b : X →* E) (p : S.rightHom.comp h = S.rightHom.comp b)
    (x : X) : ∃ a, S.inl a = h x * (b x)⁻¹ := by
  change h x * (b x)⁻¹ ∈ S.inl.range
  rw [S.range_inl_eq_ker_rightHom]
  have q := DFunLike.congr_fun p x
  change S.rightHom (h x) = S.rightHom (b x) at q
  simp [MonoidHom.mem_ker, q]

private noncomputable def delta {A E G X : Type} [Group A] [Group E] [Group G] [Group X]
    (S : GroupExtension A E G) (h b : X →* E) (p : S.rightHom.comp h = S.rightHom.comp b)
    (x : X) := (lift_diff S h b p x).choose

private theorem delta_spec {A E G X : Type} [Group A] [Group E] [Group G] [Group X]
    (S : GroupExtension A E G) (h b : X →* E) (p : S.rightHom.comp h = S.rightHom.comp b)
    (x : X) : S.inl (delta S h b p x) = h x * (b x)⁻¹ := (lift_diff S h b p x).choose_spec

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163041.main) := by
  rintro ⟨A,G,E,F,_,_,_,_,_,_,S,T,act,⟨s⟩,ns,⟨e⟩⟩
  classical
  let proj := fun h : G →* F => T.rightHom.comp h
  let base := fun f : G →* G => if h : ∃ b, proj b = f then h.choose else 1
  have bh (h : G →* F) : proj (base (proj h)) = proj h := by
    have hh : ∃ b, proj b = proj h := ⟨h,rfl⟩
    simpa only [base, dif_pos hh] using hh.choose_spec
  let d := fun h : G →* F => delta T h (base (proj h)) (bh h).symm
  let tr := fun (h : G →* F) (x : G) => S.inl (d h x) * s (proj h x)
  have coc (h : G →* F) (x y : G) : d h (x*y) = d h x * T.conjAct (base (proj h) x) (d h y) := by
    apply T.inl_injective
    rw [map_mul, GroupExtension.inl_conjAct_comm]
    simp only [d, delta_spec, map_mul, mul_inv_rev]
    group
  have trmul (h : G →* F) (x y : G) : tr h (x*y) = tr h x * tr h y := by
    have q := DFunLike.congr_fun (bh h) x
    have ac := act (s (proj h x)) (base (proj h) x) ((s.rightInverse_rightHom _).trans q.symm)
    simp only [tr, coc, map_mul, ← ac, GroupExtension.inl_conjAct_comm]
    group
  let lift (h : G →* F) : G →* E := { toFun := tr h, map_mul' := trmul h, map_one' := by simpa using (trmul h 1 1) }
  have lp (h : G →* F) (x : G) : S.rightHom (lift h x) = proj h x := by
    change S.rightHom (S.inl _ * s _) = _
    simp
  have inj : Function.Injective lift := by
    intro h k eqh
    have pq : proj h = proj k := by
      ext x
      rw [← lp, ← lp, eqh]
    ext x
    have v := DFunLike.congr_fun eqh x
    change S.inl (d h x) * s (proj h x) = S.inl (d k x) * s (proj k x) at v
    rw [pq] at v
    have dh := congrArg T.inl (S.inl_injective (mul_right_cancel v))
    simp only [d, delta_spec, pq] at dh
    exact mul_right_cancel dh
  let equiv : (G →* E) ≃ (G →* F) := { toFun := fun h => e.toMonoidHom.comp h, invFun := fun k => e.symm.toMonoidHom.comp k, left_inv := by intro h; ext x; simp, right_inv := by intro k; ext x; simp }
  have : Finite E := Finite.of_surjective (fun p : A × G => S.inl p.1 * s p.2) (by
    intro x
    have hm : x * (s (S.rightHom x))⁻¹ ∈ S.rightHom.ker := by simp [MonoidHom.mem_ker]
    rw [← S.range_inl_eq_ker_rightHom] at hm
    obtain ⟨a,ha⟩ := hm
    exact ⟨(a,S.rightHom x), by simp [ha]⟩)
  have : Finite (G →* E) := Finite.of_injective (fun h : G →* E => (h : G → E)) DFunLike.coe_injective
  have sur := Finite.surjective_of_injective (f := lift ∘ equiv) (inj.comp equiv.injective)
  obtain ⟨k,hk⟩ := sur s.toMonoidHom
  apply ns.false
  refine ⟨equiv k, ?_⟩
  intro x
  have q := lp (equiv k) x
  change lift (equiv k) = s.toMonoidHom at hk
  rw [hk] at q
  exact q.symm.trans (s.rightInverse_rightHom x)
