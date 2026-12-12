import OMAStatements.S_mo_127953

open OMA.S_mo_127953

namespace OMA.P_mo_127953

variable {A : Type*} [Group A] {g : A}

def ofElement (g x : A) : Coc g :=
  ⟨fun n => x ^ n * (g ^ n)⁻¹, fun m n => by
    dsimp
    rw [zpow_add x, zpow_add g, mul_inv_rev]
    simp [mul_assoc]⟩

@[simp] lemma ofElement_mul (x : A) (n : ℤ) :
    (ofElement g x).val n * g ^ n = x ^ n := by
  simp [ofElement]

lemma coc_power (a : Coc g) (n : ℤ) :
    a.val n * g ^ n = (a.val 1 * g ^ (1 : ℤ)) ^ n := by
  let f : ℤ → A := fun n => a.val n * g ^ n
  have add (m n : ℤ) : f (m + n) = f m * f n := by
    dsimp [f]
    rw [a.property, zpow_add g]
    simp [mul_assoc]
  have zero : f 0 = 1 := by
    have h : f 0 = f 0 * f 0 := by simpa using add 0 0
    exact (mul_left_cancel (show f 0 * 1 = f 0 * f 0 by simpa using h)).symm
  let F : Multiplicative ℤ →* A :=
    { toFun := fun m => f m.toAdd
      map_one' := zero
      map_mul' := fun m n => add m.toAdd n.toAdd }
  have hn : Multiplicative.ofAdd n = (Multiplicative.ofAdd (1 : ℤ)) ^ n := by
    simpa only [one_mul] using Int.ofAdd_mul 1 n
  change F (Multiplicative.ofAdd n) = (F (Multiplicative.ofAdd 1)) ^ n
  rw [hn, map_zpow]

variable {H : Type*} [Group H] {K : Subgroup H} {g : K}

lemma extend_mul (a : Coc g) (n : ℤ) :
    (extendCoc K g a).val n * (g : H) ^ n = ((a.val n * g ^ n : K) : H) := by
  change (a.val n : H) * (g : H) ^ n = K.subtype (a.val n * g ^ n)
  rw [map_mul, map_zpow]
  rfl

lemma neutral_iff (a : Coc g) (x : K) (hx : ∀ n : ℤ, a.val n * g ^ n = x ^ n) :
    comparison K g (Quotient.mk _ a) = neutral (g : H) ↔
      ∃ t : H, t * (x : H) = (g : H) * t := by
  let b : Coc (g : H) := ⟨fun _ => 1, by simp⟩
  change Quotient.mk _ (extendCoc K g a) = Quotient.mk _ b ↔ _
  have value (n : ℤ) : (extendCoc K g a).val n * (g : H) ^ n = (x : H) ^ n := by
    rw [extend_mul, hx]
    exact map_zpow K.subtype x n
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Quotient.exact h
    have ht1 : t * ((extendCoc K g a).val 1 * (g : H) ^ (1 : ℤ)) =
        (b.val 1 * (g : H) ^ (1 : ℤ)) * t := ht 1
    rw [value] at ht1
    exact ⟨t, by simpa [b] using ht1⟩
  · rintro ⟨t, ht⟩
    apply Quotient.sound
    refine ⟨t, fun n => ?_⟩
    change t * ((extendCoc K g a).val n * (g : H) ^ n) =
      (1 * (g : H) ^ n) * t
    rw [value, one_mul]
    exact (show SemiconjBy t (x : H) (g : H) from ht).zpow_right n

lemma rel_iff (x y : Integral K g) :
    cohom g (ofElement g x.val) (ofElement g y.val) ↔
      ∃ k : K, k * x.val = y.val * k := by
  change (∃ k : K, ∀ n : ℤ, k * ((ofElement g x.val).val n * g ^ n) =
    ((ofElement g y.val).val n * g ^ n) * k) ↔ _
  simp only [ofElement_mul]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa using hk 1⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (show SemiconjBy k x.val y.val from hk).zpow_right⟩

def toKernel : Classes K g → KernelSet K g :=
  Quotient.lift
    (fun x : Integral K g =>
      ⟨Quotient.mk _ (ofElement g x.val),
        (neutral_iff _ _ (ofElement_mul x.val)).2 x.property⟩)
    (by
      intro x y h
      obtain ⟨k, hk⟩ := h
      exact Subtype.ext (Quotient.sound ((rel_iff x y).2 ⟨k, hk 0⟩)))

lemma toKernel_bijective : Function.Bijective (toKernel (K := K) (g := g)) := by
  constructor
  · intro q r
    induction q using Quotient.inductionOn with
    | _ x =>
      induction r using Quotient.inductionOn with
      | _ y =>
        intro h
        have he : Quotient.mk (cohom g) (ofElement g x.val) =
            Quotient.mk _ (ofElement g y.val) := congrArg Subtype.val h
        obtain ⟨k, hk⟩ := (rel_iff x y).1 (Quotient.exact he)
        exact Quotient.sound ⟨k, fun _ => hk⟩
  · rintro ⟨q, hq⟩
    induction q using Quotient.inductionOn with
    | _ a =>
      let x : K := a.val 1 * g ^ (1 : ℤ)
      have hx : ∀ n : ℤ, a.val n * g ^ n = x ^ n := coc_power a
      let z : Integral K g := ⟨x, (neutral_iff a x hx).1 hq⟩
      refine ⟨Quotient.mk _ z, Subtype.ext (Quotient.sound ⟨1, fun n => ?_⟩)⟩
      change 1 * ((ofElement g x).val n * g ^ n) = (a.val n * g ^ n) * 1
      simp [hx]

end OMA.P_mo_127953

open OMA.P_mo_127953

theorem OMA.solution : type_of% @OMA.S_mo_127953.main := by
  intro H _ K g
  constructor
  · refine ⟨Equiv.ofBijective toKernel toKernel_bijective, fun x => ?_⟩
    exact ⟨ofElement g x.val, fun _ => rfl, rfl⟩
  · intro x y
    constructor
    · intro h
      obtain ⟨j, hj⟩ := Quotient.exact h
      refine ⟨⟨j, hj 0⟩, fun k l hk hl => ?_⟩
      refine ⟨k⁻¹ * l, ⟨?_, by simp⟩, fun c hc => ?_⟩
      · apply mul_left_cancel (a := k)
        calc
          k * ((k⁻¹ * l) * x.val) = l * x.val := by simp [← mul_assoc]
          _ = y.val * l := hl
          _ = k * (x.val * (k⁻¹ * l)) := by
            rw [← mul_assoc, hk, mul_assoc]
            simp
      · exact eq_inv_mul_iff_mul_eq.mpr hc.2
    · rintro ⟨⟨k, hk⟩, _⟩
      exact Quotient.sound ⟨k, fun _ => hk⟩
