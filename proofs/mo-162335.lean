import OMAStatements.S_mo_162335
import Mathlib

/-!
Part 1 is a direct computation from the dGBV axioms.  Part 2: under the `dΔ`-lemma the maps
induced by the inclusions of `ker d ⊓ ker Δ` into `ker d` and into `ker Δ` are bijective on the
quotients (standard diagram chase), so they give the required linear equivalences.  Part 3 is a
finite computation on the 16-dimensional Kodaira-Thurston model; the wedge products are computed
over the integers and transported along the cast.
-/

open OMA.S_mo_162335 in
theorem OMA.solution : type_of% @OMA.S_mo_162335.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R A _ _ _ G
    have hdΔ : ∀ x, G.d (G.Δ x) = -G.Δ (G.d x) :=
      fun x => eq_neg_of_add_eq_zero_left (G.d_Δ_anticomm x)
    have hdε : ∀ x, G.d (G.ε x) = -G.ε (G.d x) := fun x => by rw [G.ε_d, neg_neg]
    have hΔε : ∀ x, G.Δ x = 0 → G.Δ (G.ε x) = 0 := by
      intro x hx
      have h := G.ε_Δ x
      rw [hx, map_zero] at h
      exact neg_eq_zero.mp h.symm
    refine ⟨?_, ?_, ?_⟩
    · intro a b
      have e1 : G.d (G.Δ (G.ε a * b)) = G.Δ (G.ε (G.d a) * b) - G.Δ (a * G.d b) := by
        rw [hdΔ, G.d_leibniz, hdε, G.ε_invol, neg_mul, map_add, map_neg]
        abel
      have e2 : G.d (G.Δ (G.ε a) * b) = G.Δ (G.ε (G.d a)) * b - G.Δ a * G.d b := by
        rw [G.d_leibniz, hdΔ, hdε, map_neg, neg_neg, G.ε_Δ, G.ε_invol, neg_mul]
        abel
      have e3 : G.d (a * G.Δ b) = G.d a * G.Δ b - G.ε a * G.Δ (G.d b) := by
        rw [G.d_leibniz, hdΔ, mul_neg]
        abel
      show G.d (G.Δ (G.ε a * b) - G.Δ (G.ε a) * b - a * G.Δ b) =
        (G.Δ (G.ε (G.d a) * b) - G.Δ (G.ε (G.d a)) * b - G.d a * G.Δ b) -
        (G.Δ (G.ε (G.ε a) * G.d b) - G.Δ (G.ε (G.ε a)) * G.d b - G.ε a * G.Δ (G.d b))
      rw [map_sub, map_sub, e1, e2, e3, G.ε_invol]
      abel
    · intro a ha
      have ha' : G.Δ a = 0 := LinearMap.mem_ker.mp ha
      constructor
      · have h := G.d_Δ_anticomm a
        rw [ha', map_zero, zero_add] at h
        exact LinearMap.mem_ker.mpr h
      · exact LinearMap.mem_ker.mpr (hΔε a ha')
    · intro a ha b hb
      have ha' : G.Δ a = 0 := LinearMap.mem_ker.mp ha
      have hb' : G.Δ b = 0 := LinearMap.mem_ker.mp hb
      have e : dgbvBracket G a b = G.Δ (G.ε a * b) := by
        show G.Δ (G.ε a * b) - G.Δ (G.ε a) * b - a * G.Δ b = _
        rw [hΔε a ha', hb', zero_mul, mul_zero, sub_zero, sub_zero]
      refine ⟨e, ?_⟩
      rw [e, LinearMap.mem_ker, G.Δ_sq]
  · intro R A _ _ _ G hdd
    obtain ⟨h1, h2⟩ := hdd
    have hdΔ : ∀ x, G.d (G.Δ x) = -G.Δ (G.d x) :=
      fun x => eq_neg_of_add_eq_zero_left (G.d_Δ_anticomm x)
    have hΔd : ∀ x, G.Δ (G.d x) = -G.d (G.Δ x) :=
      fun x => eq_neg_of_add_eq_zero_right (G.d_Δ_anticomm x)
    have F1 : ∀ x, x ∈ LinearMap.range G.d → G.Δ x = 0 → ∃ w, x = G.d (G.Δ w) := by
      intro x hr hk
      have hm : x ∈ LinearMap.range G.d ⊓ LinearMap.ker G.Δ :=
        Submodule.mem_inf.mpr ⟨hr, LinearMap.mem_ker.mpr hk⟩
      rw [h1] at hm
      obtain ⟨w, hw⟩ := hm
      exact ⟨w, hw.symm⟩
    have F2 : ∀ x, G.d x = 0 → x ∈ LinearMap.range G.Δ → ∃ w, x = G.d (G.Δ w) := by
      intro x hk hr
      have hm : x ∈ LinearMap.ker G.d ⊓ LinearMap.range G.Δ :=
        Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr hk, hr⟩
      rw [h2] at hm
      obtain ⟨w, hw⟩ := hm
      exact ⟨w, hw.symm⟩
    have F3 : ∀ w, G.d (G.Δ w) ∈ LinearMap.range G.Δ := fun w =>
      ⟨-G.d w, by rw [map_neg]; exact (hdΔ w).symm⟩
    let K : Submodule R A := LinearMap.ker G.d ⊓ LinearMap.ker G.Δ
    let N1 : Submodule R K :=
      (LinearMap.range (G.d.domRestrict (LinearMap.ker G.Δ))).comap K.subtype
    let N2 : Submodule R (LinearMap.ker G.d) :=
      (LinearMap.range G.d).comap (LinearMap.ker G.d).subtype
    let N3 : Submodule R (LinearMap.ker G.Δ) :=
      (LinearMap.range G.Δ).comap (LinearMap.ker G.Δ).subtype
    let i1 : K →ₗ[R] LinearMap.ker G.d := Submodule.inclusion inf_le_left
    let i2 : K →ₗ[R] LinearMap.ker G.Δ := Submodule.inclusion inf_le_right
    have hK : ∀ x : K, G.d x.1 = 0 ∧ G.Δ x.1 = 0 := fun x =>
      ⟨LinearMap.mem_ker.mp (Submodule.mem_inf.mp x.2).1,
        LinearMap.mem_ker.mp (Submodule.mem_inf.mp x.2).2⟩
    have hN1 : ∀ (x : K) (w : A), x.1 = G.d (G.Δ w) → x ∈ N1 := by
      intro x w hw
      show x.1 ∈ LinearMap.range (G.d.domRestrict (LinearMap.ker G.Δ))
      exact ⟨⟨G.Δ w, LinearMap.mem_ker.mpr (G.Δ_sq w)⟩, hw.symm⟩
    have hN1' : ∀ x : K, x ∈ N1 → x.1 ∈ LinearMap.range G.d := by
      intro x hx
      obtain ⟨y, hy⟩ :=
        (show x.1 ∈ LinearMap.range (G.d.domRestrict (LinearMap.ker G.Δ)) from hx)
      exact ⟨y.1, hy⟩
    refine ⟨?_, ?_⟩
    · let H : (K ⧸ N1) →ₗ[R] (LinearMap.ker G.d ⧸ N2) :=
        Submodule.mapQ N1 N2 i1 (by
          intro x hx
          show x.1 ∈ LinearMap.range G.d
          exact hN1' x hx)
      have hinj : Function.Injective H := by
        rw [injective_iff_map_eq_zero]
        intro q hq
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        have hq' : Submodule.Quotient.mk (p := N2) (i1 x) = 0 := hq
        have hx0 : i1 x ∈ N2 := (Submodule.Quotient.mk_eq_zero N2).mp hq'
        have hx : x.1 ∈ LinearMap.range G.d := hx0
        obtain ⟨w, hw⟩ := F1 x.1 hx (hK x).2
        exact (Submodule.Quotient.mk_eq_zero _).mpr (hN1 x w hw)
      have hsurj : Function.Surjective H := by
        intro q
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        have hdx : G.d x.1 = 0 := LinearMap.mem_ker.mp x.2
        obtain ⟨w, hw⟩ := F2 (G.Δ x.1) (by rw [hdΔ, hdx, map_zero, neg_zero]) ⟨x.1, rfl⟩
        have hx'd : G.d (x.1 + G.d w) = 0 := by rw [map_add, hdx, G.d_sq, add_zero]
        have hx'Δ : G.Δ (x.1 + G.d w) = 0 := by
          rw [map_add, hw]
          exact G.d_Δ_anticomm w
        refine ⟨Submodule.Quotient.mk ⟨x.1 + G.d w, Submodule.mem_inf.mpr
          ⟨LinearMap.mem_ker.mpr hx'd, LinearMap.mem_ker.mpr hx'Δ⟩⟩, ?_⟩
        show Submodule.Quotient.mk (p := N2)
          (⟨x.1 + G.d w, LinearMap.mem_ker.mpr hx'd⟩ : LinearMap.ker G.d) =
          Submodule.Quotient.mk x
        rw [Submodule.Quotient.eq]
        show (x.1 + G.d w) - x.1 ∈ LinearMap.range G.d
        exact ⟨w, by abel⟩
      exact ⟨LinearEquiv.ofBijective H ⟨hinj, hsurj⟩, fun x => rfl⟩
    · intro q
      refine ⟨?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨w, hw⟩ := F1 (G.d x.1) ⟨x.1, rfl⟩ (LinearMap.mem_ker.mp hx)
        refine (Submodule.Quotient.mk_eq_zero N3).mpr ?_
        show G.d x.1 ∈ LinearMap.range G.Δ
        rw [hw]
        exact F3 w
      · intro x y hxy
        have hxk : G.Δ x.1 = 0 := LinearMap.mem_ker.mp x.2
        have hyk : G.Δ y.1 = 0 := LinearMap.mem_ker.mp y.2
        have hεx : G.Δ (G.ε x.1) = 0 := by
          have h := G.ε_Δ x.1
          rw [hxk, map_zero] at h
          exact neg_eq_zero.mp h.symm
        refine (Submodule.Quotient.mk_eq_zero N3).mpr ?_
        show dgbvBracket G x.1 y.1 ∈ LinearMap.range G.Δ
        refine ⟨G.ε x.1 * y.1, ?_⟩
        show G.Δ (G.ε x.1 * y.1) =
          G.Δ (G.ε x.1 * y.1) - G.Δ (G.ε x.1) * y.1 - x.1 * G.Δ y.1
        rw [hεx, hyk, zero_mul, mul_zero, sub_zero, sub_zero]
      · let H : (K ⧸ N1) →ₗ[R] (LinearMap.ker G.Δ ⧸ N3) :=
          Submodule.mapQ N1 N3 i2 (by
            intro x hx
            show x.1 ∈ LinearMap.range G.Δ
            obtain ⟨w, hw⟩ := F1 x.1 (hN1' x hx) (hK x).2
            rw [hw]
            exact F3 w)
        have hinj : Function.Injective H := by
          rw [injective_iff_map_eq_zero]
          intro q0 hq
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q0
          have hq' : Submodule.Quotient.mk (p := N3) (i2 x) = 0 := hq
          have hx0 : i2 x ∈ N3 := (Submodule.Quotient.mk_eq_zero N3).mp hq'
          have hx : x.1 ∈ LinearMap.range G.Δ := hx0
          obtain ⟨w, hw⟩ := F2 x.1 (hK x).1 hx
          exact (Submodule.Quotient.mk_eq_zero _).mpr (hN1 x w hw)
        have hsurj : Function.Surjective H := by
          intro q0
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q0
          have hxk : G.Δ x.1 = 0 := LinearMap.mem_ker.mp x.2
          obtain ⟨w, hw⟩ := F1 (G.d x.1) ⟨x.1, rfl⟩ (by rw [hΔd, hxk, map_zero, neg_zero])
          have hx'd : G.d (x.1 - G.Δ w) = 0 := by rw [map_sub, hw, sub_self]
          have hx'Δ : G.Δ (x.1 - G.Δ w) = 0 := by rw [map_sub, hxk, G.Δ_sq, sub_zero]
          refine ⟨Submodule.Quotient.mk ⟨x.1 - G.Δ w, Submodule.mem_inf.mpr
            ⟨LinearMap.mem_ker.mpr hx'd, LinearMap.mem_ker.mpr hx'Δ⟩⟩, ?_⟩
          show Submodule.Quotient.mk (p := N3)
            (⟨x.1 - G.Δ w, LinearMap.mem_ker.mpr hx'Δ⟩ : LinearMap.ker G.Δ) =
            Submodule.Quotient.mk x
          rw [Submodule.Quotient.eq]
          show (x.1 - G.Δ w) - x.1 ∈ LinearMap.range G.Δ
          exact ⟨-w, by rw [map_neg]; abel⟩
        exact ⟨LinearEquiv.ofBijective H ⟨hinj, hsurj⟩, fun x => rfl⟩
  · intro K _ h2
    have h1 : (1 : K) ≠ 0 := fun h => h2 (by rw [← one_add_one_eq_two, h, add_zero])
    have hcast : ∀ (u v : Fin 16 → ℤ) (m : Fin 16),
        ktWedge (fun i => ((u i : ℤ) : K)) (fun i => ((v i : ℤ) : K)) m =
          ((ktWedge u v m : ℤ) : K) := by
      intro u v m
      simp [ktWedge]
    have hDcast : ∀ (u : Fin 16 → ℤ) (m : Fin 16),
        ktD (fun i => ((u i : ℤ) : K)) m = ((ktD u m : ℤ) : K) := by
      intro u m
      by_cases c1 : m.val = 3
      · simp only [ktD, if_pos c1]
      · by_cases c2 : m.val = 11
        · simp only [ktD, if_neg c1, if_pos c2]
        · simp only [ktD, if_neg c1, if_neg c2, Int.cast_zero]
    have hω : ktOmega K = fun i => ((ktOmega ℤ i : ℤ) : K) := by
      funext i
      simp only [ktOmega]
      split_ifs <;> simp
    have hb : ∀ j : Fin 16, ktBasis K j = fun i => ((ktBasis ℤ j i : ℤ) : K) := by
      intro j
      funext i
      simp only [ktBasis]
      split_ifs <;> simp
    have hnb : ∀ j : Fin 16,
        (fun m => -ktBasis K j m) = fun i => (((-ktBasis ℤ j i : ℤ)) : K) := by
      intro j
      funext i
      simp only [ktBasis]
      split_ifs <;> simp
    have hall : ∀ u : Fin 16 → K, ktD (ktD u) = 0 ∧ ktStar (ktStar u) = u ∧
        ktDelta (ktDelta u) = 0 ∧ ktD (ktDelta u) + ktDelta (ktD u) = 0 ∧
        ktD (ktDelta u) = 0 := by
      intro u
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · funext m
        simp [ktD]
      · funext m
        fin_cases m <;> simp [ktStar]
      · funext m
        fin_cases m <;> simp [ktDelta, ktStar, ktD]
      · funext m
        fin_cases m <;> simp [ktDelta, ktStar, ktD]
      · funext m
        simp [ktD, ktDelta, ktStar]
    have hb34 : ktBasis K ⟨3, by omega⟩ = ktD (ktBasis K ⟨4, by omega⟩) := by
      funext m
      fin_cases m <;> simp [ktD, ktBasis]
    refine ⟨hall, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, hb34, ?_, ?_, ?_⟩⟩
    · funext m
      simp [ktD, ktOmega]
    · intro h
      have e : ktWedge (ktOmega K) (ktOmega K) ⟨15, by omega⟩ = 0 := by rw [h]; rfl
      have v : ktWedge (ktOmega ℤ) (ktOmega ℤ) ⟨15, by omega⟩ = 2 := by decide +kernel
      rw [hω, hcast, v] at e
      exact h2 (by exact_mod_cast e)
    · funext m
      simp [ktD, ktBasis]
    · intro u h
      have e : (0 : K) = 1 := congrFun h ⟨2, by omega⟩
      exact h1 e.symm
    · have hZ : ∀ m : Fin 16, ktWedge (ktOmega ℤ) (ktBasis ℤ ⟨2, by omega⟩) m =
          ktD (fun i => -ktBasis ℤ ⟨12, by omega⟩ i) m := by decide +kernel
      funext m
      rw [hω, hb ⟨2, by omega⟩, hcast, hnb, hDcast]
      exact congrArg _ (hZ m)
    · intro h
      have e : (1 : K) = 0 := congrFun h ⟨3, by omega⟩
      exact h1 e
    · funext m
      fin_cases m <;> simp [ktDelta, ktStar, ktD, ktBasis, maskDeg]
    · have s := (hall (ktBasis K ⟨4, by omega⟩)).2.2.2.1
      rw [(hall (ktBasis K ⟨4, by omega⟩)).2.2.2.2, zero_add] at s
      rw [hb34]
      exact s
    · intro u h
      rw [(hall u).2.2.2.2] at h
      have e : (0 : K) = 1 := congrFun h ⟨3, by omega⟩
      exact h1 e.symm
