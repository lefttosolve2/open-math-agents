import OMAStatements.S_mo_509304

-- Reduction mo-509304.R1 of Is the Hausdorff dimension of the Apollonian gasket irrational?
-- Credit: @para1lel
-- The radius-series exponent theorem is due to Boyd.

namespace OMA.R_mo_509304_R1

open OMA.S_mo_509304

private theorem reflect_map {A : Type*} [AddCommGroup A] (f : A →+ (ℝ × ℂ))
    (q : Fin 4 → A) (i : Fin 4) :
    (fun j => f (Function.update q i (2 • ((∑ j, q j) - q i) - q i) j)) =
      reflect (fun j => f (q j)) i := by
  funext j
  obtain rfl | h := eq_or_ne j i
  · simp [reflect, map_sub, map_nsmul, map_sum]
  · simp [reflect, Function.update_of_ne h]

private theorem foldl_reflect_map {A : Type*} [AddCommGroup A] (f : A →+ (ℝ × ℂ))
    (w : List (Fin 4)) (q : Fin 4 → A) :
    (fun j => f (w.foldl (fun a i => Function.update a i (2 • ((∑ j, a j) - a i) - a i)) q j)) =
      w.foldl reflect (fun j => f (q j)) := by
  induction w generalizing q with
  | nil => rfl
  | cons i w ih =>
    simp only [List.foldl_cons]
    rw [ih, reflect_map]

/-- The dimension of the geometric packing is its radius-series convergence exponent. -/
def H1 : Prop :=
  let P := {c : ℝ × ℂ // 0 < c.1 ∧
    c ∈ Set.range (fun wi : List (Fin 4) × Fin 4 => quad wi.1 wi.2)}
  (dimH gasket).toReal = sInf {s : ℝ | 0 < s ∧
    Summable (fun c : P => Real.rpow (1 / c.val.1) s)}

/-- Irrationality of the convergence exponent for the explicit integer reflection code.
Different reflection words producing the same triple are counted only once. -/
def H2 : Prop :=
  let seed : Fin 4 → ℤ × ℤ × ℤ := ![(-1, 0, 0), (2, 1, 0), (2, -1, 0), (3, 0, 2)]
  let step (q : Fin 4 → ℤ × ℤ × ℤ) (i : Fin 4) :=
    Function.update q i (2 • ((∑ j, q j) - q i) - q i)
  let P := {c : ℤ × ℤ × ℤ // 0 < c.1 ∧
    c ∈ Set.range (fun wi : List (Fin 4) × Fin 4 => wi.1.foldl step seed wi.2)}
  Irrational (sInf {s : ℝ | 0 < s ∧
    Summable (fun c : P => Real.rpow (1 / (c.val.1 : ℝ)) s)})

theorem main : H1 → H2 → type_of% @OMA.S_mo_509304.main := by
  intro hgeom harith
  let seed : Fin 4 → ℤ × ℤ × ℤ := ![(-1, 0, 0), (2, 1, 0), (2, -1, 0), (3, 0, 2)]
  let step (q : Fin 4 → ℤ × ℤ × ℤ) (i : Fin 4) :=
    Function.update q i (2 • ((∑ j, q j) - q i) - q i)
  let code (wi : List (Fin 4) × Fin 4) := wi.1.foldl step seed wi.2
  let P := {c : ℤ × ℤ × ℤ // 0 < c.1 ∧ c ∈ Set.range code}
  let Q := {c : ℝ × ℂ // 0 < c.1 ∧
    c ∈ Set.range (fun wi : List (Fin 4) × Fin 4 => quad wi.1 wi.2)}
  let encode : (ℤ × ℤ × ℤ) →+ (ℝ × ℂ) :=
    { toFun := fun c => (c.1, Complex.mk c.2.1 c.2.2)
      map_zero' := by
        apply Prod.ext
        · norm_num
        · apply Complex.ext <;> norm_num
      map_add' := by
        intro a b
        apply Prod.ext
        · change ((a.1 + b.1 : ℤ) : ℝ) = (a.1 : ℝ) + (b.1 : ℝ)
          exact Int.cast_add a.1 b.1
        · apply Complex.ext <;> simp [Int.cast_add] }
  have hseed : (fun j => encode (seed j)) = q₀ := by
    funext j
    fin_cases j <;> apply Prod.ext
    all_goals
      (try apply Complex.ext) <;>
        norm_num [seed, encode, q₀, Complex.mul_re, Complex.mul_im]
  have hcode (wi : List (Fin 4) × Fin 4) : encode (code wi) = quad wi.1 wi.2 := by
    have he := congrFun (foldl_reflect_map encode wi.1 seed) wi.2
    rw [hseed] at he
    exact he
  have hinj : Function.Injective encode := by
    intro a b hab
    have h₁ : (a.1 : ℝ) = (b.1 : ℝ) := congrArg Prod.fst hab
    have h₂ : (a.2.1 : ℝ) = (b.2.1 : ℝ) := congrArg (fun z => z.2.re) hab
    have h₃ : (a.2.2 : ℝ) = (b.2.2 : ℝ) := congrArg (fun z => z.2.im) hab
    exact Prod.ext (by exact_mod_cast h₁) (Prod.ext (by exact_mod_cast h₂) (by exact_mod_cast h₃))
  let toCircle (c : P) : Q := ⟨encode c.val, by
    obtain ⟨hp, ⟨wi, hwi⟩⟩ := c.property
    constructor
    · change 0 < (c.val.1 : ℝ)
      exact_mod_cast hp
    · exact ⟨wi, (hcode wi).symm.trans (congrArg encode hwi)⟩⟩
  have hbij : Function.Bijective toCircle := by
    constructor
    · intro a b hab
      exact Subtype.ext (hinj (congrArg Subtype.val hab))
    · intro c
      obtain ⟨hp, ⟨wi, hwi⟩⟩ := c.property
      have he : encode (code wi) = c.val := (hcode wi).trans hwi
      refine ⟨⟨code wi, ⟨?_, ⟨wi, rfl⟩⟩⟩, Subtype.ext he⟩
      rw [← he] at hp
      change 0 < ((code wi).1 : ℝ) at hp
      exact_mod_cast hp
  let e : P ≃ Q := Equiv.ofBijective toCircle hbij
  have hs : {s : ℝ | 0 < s ∧ Summable (fun c : Q => Real.rpow (1 / c.val.1) s)} =
      {s : ℝ | 0 < s ∧ Summable (fun c : P => Real.rpow (1 / (c.val.1 : ℝ)) s)} := by
    ext s
    change (0 < s ∧ Summable (fun c : Q => Real.rpow (1 / c.val.1) s)) ↔
      (0 < s ∧ Summable (fun c : P => Real.rpow (1 / (c.val.1 : ℝ)) s))
    exact and_congr_right fun _ => e.summable_iff.symm
  change (dimH gasket).toReal = sInf _ at hgeom
  change Irrational (sInf _) at harith
  change Irrational (dimH gasket).toReal
  rw [hgeom, hs]
  exact harith

end OMA.R_mo_509304_R1
