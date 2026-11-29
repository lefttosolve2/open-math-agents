import OMAStatements.S_mo_208963

/-!
Use a characteristic-zero field with variables indexed by the powerset
of the proposed recipient. Any map from the product with S would have
to be injective on this field factor, contradicting Cantor's argument.
-/

namespace LiftObstruction

open Function

private theorem field_factor_injective
    {p : ℕ} (hp : 0 < p) {S R K : Type}
    [CommRing S] [CharP S p] [CommRing R] [CharZero R] [CommRing K]
    (hunit : ∀ x : K, x ≠ 0 → IsUnit x)
    (f : S × K →+* R) : Injective (fun x : K => f (0,x)) := by
  intro x y he
  change f (0,x) = f (0,y) at he
  by_contra hn
  have hxy : x-y ≠ 0 := sub_ne_zero.mpr hn
  have hz : f (0,x-y) = 0 := by
    calc
      f (0,x-y) = f ((0,x)-(0,y)) := by congr 1; ext <;> simp
      _ = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨u,hu⟩ := hunit (x-y) hxy
  have h1 : f (0,1) = 0 := by
    calc
      f (0,1) = f ((0,x-y)*(0,(↑(u⁻¹) : K))) := by
        congr 1
        ext <;> simp [←hu]
      _ = 0 := by rw [map_mul,hz,zero_mul]
  have hp0 : f (0,(p : K)) = 0 := by
    calc
      f (0,(p : K)) = f ((0,1)*(0,(p : K))) := by congr 1; ext <;> simp
      _ = 0 := by rw [map_mul,h1,zero_mul]
  have hpc : (p : S × K) = (0,(p : K)) := by
    apply Prod.ext
    · exact CharP.cast_eq_zero S p
    · rfl
  have hr : (p : R) = 0 := by rw [←map_natCast f,hpc,hp0]
  exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)) hr

private theorem obstruction_of_large_field (p : ℕ) (hp : 0 < p)
    (S : Type) [CommRing S] [CharP S p] (R : Type) [CommRing R] [CharZero R]
    (K : Type) [CommRing K] [CharZero K]
    (hunit : ∀ t : K, t ≠ 0 → IsUnit t) (x : Set R → K) (hx : Injective x) :
    ∃ (T : Type) (hT : CommRing T),
      letI := hT
      CharZero T ∧
        (∃ q : T →+* S, Surjective q ∧
          RingHom.ker q = Ideal.span ({(p : T)} : Set T)) ∧
        IsEmpty (T →+* R) := by
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  obtain ⟨up,hup⟩ := hunit (p : K) hpK
  let T := S × K
  refine ⟨T,inferInstanceAs (CommRing (S × K)),?_,?_,?_⟩
  · constructor
    intro a b h
    exact Nat.cast_injective (congrArg Prod.snd h : (a : K) = (b : K))
  · let q := RingHom.fst S K
    refine ⟨q,fun s => ⟨(s,0),rfl⟩,?_⟩
    ext a
    rw [Ideal.mem_span_singleton]
    change a.1 = 0 ↔ (p : S × K) ∣ a
    constructor
    · intro h
      refine ⟨(0,(↑(up⁻¹) : K) * a.2),?_⟩
      apply Prod.ext
      · simpa using h
      · change a.2 = (p : K) * ((↑(up⁻¹) : K) * a.2)
        simp [←hup, ←mul_assoc]
    · rintro ⟨b,hb⟩
      have h := congrArg Prod.fst hb
      change a.1 = (p : S) * b.1 at h
      simpa only [CharP.cast_eq_zero S p,zero_mul] using h
  · refine ⟨fun f => ?_⟩
    change S × K →+* R at f
    have hf : Injective (fun t : K => f (0,t)) :=
      field_factor_injective (S:=S) (R:=R) (K:=K) hp hunit f
    exact cantor_injective _ (hf.comp hx)

theorem no_universal_lift (p : ℕ) (hp : 0 < p)
    (S : Type) [CommRing S] [CharP S p] (R : Type) [CommRing R] [CharZero R] :
    ∃ (T : Type) (hT : CommRing T),
      letI := hT
      CharZero T ∧
        (∃ q : T →+* S, Surjective q ∧
          RingHom.ker q = Ideal.span ({(p : T)} : Set T)) ∧
        IsEmpty (T →+* R) := by
  let P := MvPolynomial (Set R) ℚ
  let K := FractionRing P
  haveI : CharZero K := inferInstanceAs (CharZero (FractionRing (MvPolynomial (Set R) ℚ)))
  let x (s : Set R) : K := algebraMap P K (MvPolynomial.X s)
  have hx : Injective x :=
    (IsFractionRing.injective P K).comp MvPolynomial.X_injective
  have hunit (z : K) (hz : z ≠ 0) : IsUnit z := by
    obtain ⟨⟨a,s⟩,he⟩ := IsLocalization.surj (nonZeroDivisors P) z
    have hs := IsLocalization.map_units K s
    have ha : a ≠ 0 := by
      intro hn
      have h : z * algebraMap P K s = 0 := by simpa [hn] using he
      exact hz ((mul_eq_zero.mp h).resolve_right hs.ne_zero)
    have hau := IsLocalization.map_units K
      (⟨a,mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩ : nonZeroDivisors P)
    exact (IsUnit.mul_iff.mp (he ▸ hau : IsUnit (z * algebraMap P K s))).1
  exact obstruction_of_large_field p hp S R K hunit x hx

end LiftObstruction

theorem OMA.solution : type_of% @OMA.S_mo_208963.main :=
  LiftObstruction.no_universal_lift

