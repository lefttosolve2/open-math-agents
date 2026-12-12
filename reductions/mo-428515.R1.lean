import OMAStatements.S_mo_428515

-- Credit: @para1lel

namespace OMA.R_mo_428515_R1

open OMA.S_mo_428515 Filter

private structure Stage (k : ℕ) (degree : Fin k → ℕ) (bound : ℕ) where
  carrier : Type
  group : Group carrier
  finite : Finite carrier
  coefficients : (i : Fin k) → Fin (degree i + 1) → carrier
  rightSide : Fin k → carrier
  covers : ∀ x : carrier, ∃ i : Fin k,
    @polyEval carrier group (degree i) (coefficients i) x = rightSide i
  separates : ∀ n, 1 ≤ n → n ≤ bound → ∀ (a : Fin (n + 1) → carrier) (b : carrier),
    ∃ x : carrier, @polyEval carrier group n a x ≠ b

private def eventualCon (G : ℕ → Type) [∀ i, Group (G i)] (F : Filter ℕ) :
    Con ((i : ℕ) → G i) where
  toSetoid := productSetoid F G
  mul' a b := a.mp (b.mono fun _ hb ha => congrArg₂ (· * ·) ha hb)

private lemma map_polyEval {A B : Type} [Group A] [Group B] (f : A →* B)
    (n : ℕ) (a : Fin (n + 1) → A) (x : A) :
    f (polyEval n a x) = polyEval n (fun i => f (a i)) (f x) := by
  simp [polyEval, map_list_prod, List.map_ofFn, Function.comp_def]

private lemma quotient_polyEval_iff (G : ℕ → Type) [∀ i, Group (G i)] (F : Filter ℕ)
    (n : ℕ) (a : Fin (n + 1) → (i : ℕ) → G i) (x b : (i : ℕ) → G i) :
    let c := eventualCon G F
    polyEval n (fun i => c.mk' (a i)) (c.mk' x) = c.mk' b ↔
      ∀ᶠ j in F, polyEval n (fun i => a i j) (x j) = b j := by
  dsimp only
  let c := eventualCon G F
  change polyEval n (fun i => c.mk' (a i)) (c.mk' x) = c.mk' b ↔ _
  rw [← map_polyEval]
  refine c.eq.trans ?_
  change (∀ᶠ j in F, polyEval n a x j = b j) ↔ _
  have hEval (j : ℕ) : polyEval n a x j = polyEval n (fun i => a i j) (x j) := by
    let evaluation : ((i : ℕ) → G i) →* G j :=
      { toFun := fun y => y j, map_one' := rfl, map_mul' := fun _ _ => rfl }
    exact map_polyEval evaluation n a x
  exact eventually_congr (Eventually.of_forall fun j => by rw [hEval])

private lemma quotient_covers {k : ℕ} {degree : Fin k → ℕ} (S : (j : ℕ) → Stage k degree j)
    (hdegree : ∀ i, 1 ≤ degree i) :
    let G (j : ℕ) := (S j).carrier
    letI (j : ℕ) : Group (G j) := (S j).group
    let F := (hyperfilter ℕ : Filter ℕ)
    let c := eventualCon G F
    (∀ A : Set c.Quotient, IsAlgebraicSet A → A ≠ Set.univ) ∧
      ∃ (A : Fin k → Set c.Quotient), (∀ i, IsAlgebraicSet (A i)) ∧
        ∀ x : c.Quotient, ∃ i, x ∈ A i := by
  classical
  dsimp only
  let G (j : ℕ) := (S j).carrier
  letI (j : ℕ) : Group (G j) := (S j).group
  let F := (hyperfilter ℕ : Filter ℕ)
  let c := eventualCon G F
  change (∀ A : Set c.Quotient, IsAlgebraicSet A → A ≠ Set.univ) ∧
    ∃ (A : Fin k → Set c.Quotient), (∀ i, IsAlgebraicSet (A i)) ∧
      ∀ x : c.Quotient, ∃ i, x ∈ A i
  constructor
  · intro A hA hAll
    obtain ⟨n, a, b, hn, rfl⟩ := hA
    choose coeff hcoeff using fun i => c.mk'_surjective (a i)
    obtain ⟨rhs, hrhs⟩ := c.mk'_surjective b
    have hx (j : ℕ) : ∃ x : G j, n ≤ j → polyEval n (fun i => coeff i j) x ≠ rhs j := by
      by_cases hj : n ≤ j
      · obtain ⟨x, hx⟩ := (S j).separates n hn hj (fun i => coeff i j) (rhs j)
        exact ⟨x, fun _ => hx⟩
      · exact ⟨1, fun h => False.elim (hj h)⟩
    choose point hpoint using hx
    have hlarge : ∀ᶠ j in F, n ≤ j := Nat.hyperfilter_le_atTop (eventually_ge_atTop n)
    have bad : ∀ᶠ j in F, polyEval n (fun i => coeff i j) (point j) ≠ rhs j := hlarge.mono hpoint
    have all : polyEval n a (c.mk' point) = b := by
      change c.mk' point ∈ {x | polyEval n a x = b}
      rw [hAll]
      exact Set.mem_univ _
    have coeff_eq : (fun i => c.mk' (coeff i)) = a := funext hcoeff
    rw [← coeff_eq, ← hrhs] at all
    have good := (quotient_polyEval_iff G F n coeff point rhs).1 all
    obtain ⟨j, hbad, hgood⟩ := (bad.and good).exists
    exact hbad hgood
  · let coeff (i : Fin k) (q : Fin (degree i + 1)) (j : ℕ) : G j := (S j).coefficients i q
    let rhs (i : Fin k) (j : ℕ) : G j := (S j).rightSide i
    let A (i : Fin k) : Set c.Quotient :=
      {x | polyEval (degree i) (fun q => c.mk' (coeff i q)) x = c.mk' (rhs i)}
    refine ⟨A, fun i => ⟨degree i, _, _, hdegree i, rfl⟩, ?_⟩
    intro x
    obtain ⟨point, rfl⟩ := c.mk'_surjective x
    have hcover : ∀ᶠ j in F, ∃ i : Fin k,
        polyEval (degree i) (fun q => coeff i q j) (point j) = rhs i j :=
      Eventually.of_forall fun j => (S j).covers (point j)
    obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 hcover
    exact ⟨i, (quotient_polyEval_iff G F (degree i) (coeff i) point (rhs i)).2 hi⟩

private def coverAt (k bound : ℕ) : Prop :=
  ∃ degree : Fin k → ℕ, (∀ i, 1 ≤ degree i) ∧ Nonempty (Stage k degree bound)

private lemma fixed_degrees {k limit : ℕ}
    (h : ∀ bound, ∃ degree : Fin k → ℕ, (∀ i, 1 ≤ degree i ∧ degree i ≤ limit) ∧
      Nonempty (Stage k degree bound)) :
    ∃ degree : Fin k → ℕ, (∀ i, 1 ≤ degree i) ∧ ∀ bound, Nonempty (Stage k degree bound) := by
  classical
  choose d hd hS using h
  let shape (j : ℕ) (i : Fin k) : Fin (limit + 1) := ⟨d j i, Nat.lt_succ_of_le (hd j i).2⟩
  have hshape : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∃ a, shape j = a :=
    Eventually.of_forall fun j => ⟨shape j, rfl⟩
  obtain ⟨a, ha⟩ := Ultrafilter.eventually_exists_iff.1 hshape
  let degree (i : Fin k) : ℕ := (a i).val
  have heq (j : ℕ) (hj : shape j = a) : d j = degree :=
    funext fun i => congrArg Fin.val (congrFun hj i)
  refine ⟨degree, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := ha.exists
    rw [← heq j hj]
    exact fun i => (hd j i).1
  · intro bound
    obtain ⟨j, hj, hlarge⟩ := (ha.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop bound))).exists
    have hs : Nonempty (Stage k degree j) := heq j hj ▸ hS j
    obtain ⟨S⟩ := hs
    exact ⟨⟨S.carrier, S.group, S.finite, S.coefficients, S.rightSide, S.covers,
      fun n hn hnb => S.separates n hn (hnb.trans hlarge)⟩⟩

/-- Finite multiplication tables that defeat all constant equations up to any given
positive degree bound still admit covers with a uniform number of equations. -/
def H1 : Prop := ∃ k : ℕ, ∀ bound, coverAt k bound

/-- Whenever a fixed cover size works at every separation bound, the same cover size
works with a uniform upper bound on the degrees of its covering equations. -/
def H2 : Prop :=
  ∀ k : ℕ, (∀ bound, coverAt k bound) → ∃ limit : ℕ, ∀ bound,
    ∃ degree : Fin k → ℕ, (∀ i, 1 ≤ degree i ∧ degree i ≤ limit) ∧
      Nonempty (Stage k degree bound)

theorem main : H1 → H2 → type_of% @OMA.S_mo_428515.main := by
  classical
  intro h₁ h₂
  obtain ⟨k, hk⟩ := h₁
  obtain ⟨limit, hlimit⟩ := h₂ k hk
  obtain ⟨degree, hdegree, stages⟩ := fixed_degrees hlimit
  let S (j : ℕ) := (stages j).some
  let G (j : ℕ) := (S j).carrier
  letI (j : ℕ) : Group (G j) := (S j).group
  let c := eventualCon G (hyperfilter ℕ)
  obtain ⟨hproper, A, halg, hcover⟩ := quotient_covers S hdegree
  exact ⟨c.Quotient, inferInstance, hproper, k, A, halg, hcover⟩

end OMA.R_mo_428515_R1
