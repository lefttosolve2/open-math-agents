import OMAStatements.S_mo_355990

private structure GenDih where
  flip : Bool
  vec : ℕ → ZMod 3

private def genMul (x y : GenDih) : GenDih :=
  ⟨xor x.flip y.flip, if x.flip then x.vec - y.vec else x.vec + y.vec⟩

private def genOne : GenDih := ⟨false, 0⟩

private def genInv (x : GenDih) : GenDih :=
  ⟨x.flip, if x.flip then x.vec else -x.vec⟩

private instance : Group GenDih where
  one := genOne
  mul := genMul
  inv := genInv
  mul_assoc := by
    intro ⟨fa, va⟩ ⟨fb, vb⟩ ⟨fc, vc⟩
    change genMul (genMul ⟨fa, va⟩ ⟨fb, vb⟩) ⟨fc, vc⟩ =
      genMul ⟨fa, va⟩ (genMul ⟨fb, vb⟩ ⟨fc, vc⟩)
    cases fa <;> cases fb <;> cases fc <;>
      simp only [genMul, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] <;>
      apply congrArg (GenDih.mk _) <;> abel
  one_mul := by
    intro ⟨fa, va⟩
    change genMul genOne ⟨fa, va⟩ = ⟨fa, va⟩
    cases fa <;>
      simp only [genMul, genOne, Bool.false_xor, Bool.false_eq_true, ↓reduceIte] <;>
      apply congrArg (GenDih.mk _) <;> abel
  mul_one := by
    intro ⟨fa, va⟩
    change genMul ⟨fa, va⟩ genOne = ⟨fa, va⟩
    cases fa <;>
      simp only [genMul, genOne, Bool.xor_false, Bool.false_eq_true, ↓reduceIte] <;>
      apply congrArg (GenDih.mk _) <;> abel
  inv_mul_cancel := by
    intro ⟨fa, va⟩
    change genMul (genInv ⟨fa, va⟩) ⟨fa, va⟩ = genOne
    cases fa <;>
      simp only [genMul, genInv, genOne, Bool.xor_self, Bool.false_eq_true, ↓reduceIte] <;>
      apply congrArg (GenDih.mk _) <;> abel

private lemma genDih_pow_six (g : GenDih) : g ^ 6 = 1 := by
  cases g with | mk f v =>
  cases f
  · have h3 : (⟨false, v⟩ : GenDih) ^ 3 = 1 := by
      rw [pow_succ, pow_succ, pow_one]
      have hv : v + v + v = 0 := by
        ext n
        change v n + v n + v n = 0
        have h3z : (3 : ZMod 3) = 0 := by decide
        linear_combination (v n) * h3z
      exact congrArg (GenDih.mk false) hv
    rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, h3, one_pow]
  · have h2 : (⟨true, v⟩ : GenDih) ^ 2 = 1 := by
      rw [sq]
      exact congrArg (GenDih.mk false) (sub_self v)
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, h2, one_pow]

private lemma genDih_locally_finite (H : Subgroup GenDih) (hH : H.FG) : Finite H := by
  obtain ⟨S, rfl⟩ := hH
  let V : AddSubgroup (ℕ → ZMod 3) := AddSubgroup.closure (GenDih.vec '' (S : Set GenDih))
  have hV_fin : Finite V := by
    let φ : (S → ZMod 3) → (ℕ → ZMod 3) := fun c n => ∑ s : S, c s * s.1.vec n
    have hV_sub : (V : Set (ℕ → ZMod 3)) ⊆ Set.range φ := by
      intro v hv
      induction hv using AddSubgroup.closure_induction with
      | mem x hx =>
        rcases hx with ⟨s, hs, rfl⟩
        classical
        refine ⟨fun t => if t = ⟨s, hs⟩ then 1 else 0, ?_⟩
        ext n
        dsimp only [φ]
        rw [Finset.sum_eq_single ⟨s, hs⟩]
        · simp
        · intro t _ ht
          simp [ht]
        · intro h
          exact absurd (Finset.mem_univ _) h
      | zero =>
        refine ⟨0, ?_⟩
        ext n
        simp [φ]
      | add x y _ _ ihx ihy =>
        rcases ihx with ⟨cx, rfl⟩
        rcases ihy with ⟨cy, rfl⟩
        refine ⟨cx + cy, ?_⟩
        ext n
        dsimp only [φ]
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      | neg x _ ihx =>
        rcases ihx with ⟨cx, rfl⟩
        refine ⟨-cx, ?_⟩
        ext n
        dsimp only [φ]
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have hrange_fin : (Set.range φ).Finite := Set.finite_range φ
    exact (hrange_fin.subset hV_sub).to_subtype
  let K : Subgroup GenDih :=
    { carrier := {g : GenDih | g.vec ∈ V}
      one_mem' := V.zero_mem
      mul_mem' := by
        intro a b ha hb
        change (if a.flip then a.vec - b.vec else a.vec + b.vec) ∈ V
        cases a.flip
        · exact V.add_mem ha hb
        · exact V.sub_mem ha hb
      inv_mem' := by
        intro a ha
        change (if a.flip then a.vec else -a.vec) ∈ V
        cases a.flip
        · exact V.neg_mem ha
        · exact ha }
  have hle : Subgroup.closure (S : Set GenDih) ≤ K := by
    rw [Subgroup.closure_le]
    intro s hs
    exact AddSubgroup.subset_closure ⟨s, hs, rfl⟩
  have hK_fin : Finite K := by
    refine Finite.of_injective (f := fun g : K => (g.1.flip, (⟨g.1.vec, g.2⟩ : V))) ?_
    intro a b hab
    apply Subtype.ext
    cases ha : a.1 with | mk fa va =>
    cases hb : b.1 with | mk fb vb =>
    simp only [ha, hb, Prod.mk.injEq, Subtype.mk.injEq] at hab
    rw [hab.1, hab.2]
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

private lemma genDih_comm_of_flip_true {x y : GenDih} (hx : x.flip = true)
    (hcomm : x * y = y * x) (hy1 : y ≠ 1) : y = x := by
  cases x with | mk fx vx =>
  cases y with | mk fy vy =>
  dsimp only at hx
  subst hx
  cases fy
  · exfalso
    have hvec : vx - vy = vy + vx := congrArg GenDih.vec hcomm
    have hvy : vy = 0 := by
      ext n
      have hn : vx n - vy n = vy n + vx n := congrFun hvec n
      have h2 : (2 : ZMod 3) * vy n = 0 := by linear_combination -hn
      have h2ne : (2 : ZMod 3) ≠ 0 := by decide
      exact (mul_eq_zero.mp h2).resolve_left h2ne
    exact hy1 (congrArg (GenDih.mk false) hvy)
  · have hvec : vx - vy = vy - vx := congrArg GenDih.vec hcomm
    have hEq : vy = vx := by
      ext n
      have hn : vx n - vy n = vy n - vx n := congrFun hvec n
      have h2 : (2 : ZMod 3) * (vy n - vx n) = 0 := by linear_combination -hn
      have h2ne : (2 : ZMod 3) ≠ 0 := by decide
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h2ne)
    exact congrArg (GenDih.mk true) hEq

theorem OMA.solution : type_of% @OMA.S_mo_355990.main := by
  refine ⟨GenDih, inferInstance, ?_, genDih_locally_finite, ⟨6, by norm_num, genDih_pow_six⟩, ?_⟩
  · refine Infinite.of_injective (fun n : ℕ => GenDih.mk false (fun k => if k = n then 1 else 0)) ?_
    intro m n h
    have hvec := congrFun (congrArg GenDih.vec h) m
    simp only [↓reduceIte] at hvec
    by_contra hne
    rw [if_neg hne] at hvec
    exact (by decide : (1 : ZMod 3) ≠ 0) hvec
  · intro A B _ _ ⟨e⟩
    by_contra h
    push Not at h
    rcases h with ⟨hA, hB⟩
    obtain ⟨a, ha⟩ := exists_ne (1 : A)
    obtain ⟨b, hb⟩ := exists_ne (1 : B)
    let φ := e.symm
    have hcomm_ab : ∀ (u : A) (v : B), φ (u, 1) * φ (1, v) = φ (1, v) * φ (u, 1) := by
      intro u v
      rw [← map_mul, ← map_mul]
      congr 1
      ext <;> simp
    let t : GenDih := ⟨true, 0⟩
    obtain ⟨⟨a', b'⟩, ht⟩ := φ.surjective t
    have hsplit : φ (a', 1) * φ (1, b') = t := by
      rw [← map_mul]
      simpa using ht
    have hflip_xor : xor (φ (a', 1)).flip (φ (1, b')).flip = true :=
      congrArg GenDih.flip hsplit
    have hflip_or : (φ (a', 1)).flip = true ∨ (φ (1, b')).flip = true := by
      cases h1 : (φ (a', 1)).flip <;> cases h2 : (φ (1, b')).flip <;> simp_all
    rcases hflip_or with h1 | h2
    · have hne1 : φ (1, b) ≠ 1 := by
        intro h0
        have := φ.injective (h0.trans (map_one φ).symm)
        exact hb (congrArg Prod.snd this)
      have heq : φ (1, b) = φ (a', 1) :=
        genDih_comm_of_flip_true h1 (hcomm_ab a' b) hne1
      have hpair := φ.injective heq
      exact hb (congrArg Prod.snd hpair)
    · have hne1 : φ (a, 1) ≠ 1 := by
        intro h0
        have := φ.injective (h0.trans (map_one φ).symm)
        exact ha (congrArg Prod.fst this)
      have heq : φ (a, 1) = φ (1, b') :=
        genDih_comm_of_flip_true h2 (hcomm_ab a b').symm hne1
      have hpair := φ.injective heq
      exact ha (congrArg Prod.fst hpair)
