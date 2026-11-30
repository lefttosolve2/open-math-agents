import OMAStatements.S_mo_461987

noncomputable section

open scoped commutatorElement

private abbrev R := ZMod 2
private abbrev V := ℕ →₀ R

private def dot (a b : V) : R := Finsupp.linearCombination R (fun i => b i) a

private theorem add_dot (a b c : V) : dot (a + b) c = dot a c + dot b c :=
  map_add (Finsupp.linearCombination R fun i => c i) a b

private theorem dot_add (a b c : V) : dot a (b + c) = dot a b + dot a c := by
  simp [dot, Finsupp.linearCombination_apply, Finsupp.sum, mul_add, Finset.sum_add_distrib]

private theorem zero_dot (a : V) : dot 0 a = 0 := map_zero _

private theorem dot_zero (a : V) : dot a 0 = 0 := by
  simp [dot, Finsupp.linearCombination_apply, Finsupp.sum]

private theorem neg_dot (a b : V) : dot (-a) b = -dot a b := map_neg _ _

private theorem dot_neg (a b : V) : dot a (-b) = -dot a b := by
  simp [dot, Finsupp.linearCombination_apply, Finsupp.sum]

-- This realizes the restricted central product suggested by YCor on MathOverflow 461987.
private structure Heisenberg where
  x : V
  y : V
  z : R

private theorem Heisenberg.ext {a b : Heisenberg}
    (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  simp_all

private def mul (a b : Heisenberg) : Heisenberg :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z + dot a.x b.y⟩

private def inv (a : Heisenberg) : Heisenberg := ⟨-a.x, -a.y, -a.z + dot a.x a.y⟩

private instance : Mul Heisenberg := ⟨mul⟩
private instance : One Heisenberg := ⟨⟨0, 0, 0⟩⟩
private instance : Inv Heisenberg := ⟨inv⟩

private instance : Group Heisenberg := Group.ofLeftAxioms
  (by intro a b c; change mul (mul a b) c = mul a (mul b c); apply Heisenberg.ext <;> simp only [mul, add_dot, dot_add] <;> abel)
  (by intro a; change mul ⟨0, 0, 0⟩ a = a; apply Heisenberg.ext <;> simp [mul, zero_dot])
  (by intro a; change mul (inv a) a = ⟨0, 0, 0⟩; apply Heisenberg.ext <;>
    simp only [mul, inv, neg_dot] <;> abel)

private theorem heis_comm (a b : Heisenberg) :
    ⁅a, b⁆ = ⟨0, 0, dot a.x b.y - dot b.x a.y⟩ := by
  rw [commutatorElement_def]
  change mul (mul (mul a b) (inv a)) (inv b) = _
  apply Heisenberg.ext <;>
    simp only [mul, inv, add_dot, neg_dot, dot_neg] <;> abel

private def forget : Heisenberg →* Multiplicative (V × V) where
  toFun a := Multiplicative.ofAdd (a.x, a.y)
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem comm_le : commutator Heisenberg ≤ forget.ker := by
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  change forget ⁅a, b⁆ = 1
  rw [heis_comm]
  rfl

private instance : Finite (commutator Heisenberg) := by
  apply Finite.of_injective (fun a : commutator Heisenberg => a.val.z)
  intro a b hab
  have coords (u : commutator Heisenberg) : (u.val.x, u.val.y) = (0, 0) :=
    Multiplicative.ofAdd.injective (comm_le u.property)
  exact Subtype.ext (Heisenberg.ext
    ((congrArg Prod.fst (coords a)).trans (congrArg Prod.fst (coords b)).symm)
    ((congrArg Prod.snd (coords a)).trans (congrArg Prod.snd (coords b)).symm) hab)

private def e (i : ℕ) : V := Finsupp.single i 1

private def a (i : ℕ) : Heisenberg := ⟨e i, 0, 0⟩
private def b (i : ℕ) : Heisenberg := ⟨0, e i, 0⟩

private theorem pair_dot (i j : ℕ) : dot (e i) (e j) = if j = i then 1 else 0 := by
  simp [dot, e, Finsupp.single_apply]

private theorem not_virtually_commutative (K : Subgroup Heisenberg) [K.FiniteIndex] :
    ¬ ⁅K, K⁆ ≤ ⊥ := by
  classical
  intro h
  let f (i : ℕ) : (Heisenberg ⧸ K) × (Heisenberg ⧸ K) := (a i, b i)
  obtain ⟨s, hs⟩ := Finite.exists_infinite_fiber f
  let _ := hs
  let u := Infinite.natEmbedding (f ⁻¹' {s})
  let i := (u 0).val
  let j := (u 1).val
  let k := (u 2).val
  have hu (m : ℕ) : f (u m).val = s := (u m).property
  have hne {m n : ℕ} (hmn : m ≠ n) : (u m).val ≠ (u n).val :=
    fun eq => hmn (u.injective (Subtype.ext eq))
  have hij : i ≠ j := hne (by decide)
  have hki : k ≠ i := hne (by decide)
  have hkj : k ≠ j := hne (by decide)
  have ha : (a j)⁻¹ * a i ∈ K :=
    QuotientGroup.eq.mp (congrArg Prod.fst ((hu 1).trans (hu 0).symm))
  have hb : (b k)⁻¹ * b i ∈ K :=
    QuotientGroup.eq.mp (congrArg Prod.snd ((hu 2).trans (hu 0).symm))
  have hc : ⁅(a j)⁻¹ * a i, (b k)⁻¹ * b i⁆ = 1 :=
    Subgroup.mem_bot.mp (h (Subgroup.commutator_mem_commutator ha hb))
  have hz := congrArg Heisenberg.z hc
  change (⁅mul (inv (a j)) (a i), mul (inv (b k)) (b i)⁆).z = 0 at hz
  rw [heis_comm] at hz
  simp [mul, inv, a, b, add_dot, dot_add, neg_dot, dot_neg, zero_dot, dot_zero,
    pair_dot, hij, hki, hkj] at hz

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461987.main) := by
  intro h
  obtain ⟨K, hK, hk⟩ := h Heisenberg ⊥ bot_le (by infer_instance)
    (by rw [Subgroup.relIndex_bot_left]; exact Nat.card_pos.ne')
  exact not_virtually_commutative K hk

end
