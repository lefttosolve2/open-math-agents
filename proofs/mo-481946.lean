import OMAStatements.S_mo_481946

/-!
# A five-element counterexample in the Klein bottle group

For the question by navashree chanania, https://mathoverflow.net/questions/481946.
Model the Klein bottle group on pairs of integers: the first coordinate acts on
translations by changing their sign when odd. Lexicographic order is preserved
by right translation. Two odd elements fail to commute, but deleting the maximum
of our set removes only two products. Proof and formalization: AndrewG179.
-/
namespace Klein481946

structure K where
  v : ℤ
  u : ℤ

private theorem eqK {a b : K} (h : a.v = b.v) (e : a.u = b.u) : a = b := by
  cases a; cases b; congr

private def twist (n x : ℤ) : ℤ := if n % 2 = 0 then x else -x

instance : Group K where
  one := ⟨0,0⟩
  mul a b := ⟨a.v + b.v, a.u + twist a.v b.u⟩
  inv a := ⟨-a.v, -twist (-a.v) a.u⟩
  one_mul a := by
    apply eqK
    · change 0 + a.v = a.v; omega
    · change 0 + twist 0 a.u = a.u; simp [twist]
  mul_one a := by
    apply eqK
    · change a.v + 0 = a.v; omega
    · change a.u + twist a.v 0 = a.u; simp [twist]
  mul_assoc a b c := by
    apply eqK
    · change a.v + b.v + c.v = a.v + (b.v + c.v); omega
    · change a.u + twist a.v b.u + twist (a.v + b.v) c.u = a.u + twist a.v (b.u + twist b.v c.u)
      unfold twist; split_ifs <;> omega
  inv_mul_cancel a := by
    apply eqK
    · change -a.v + a.v = 0; omega
    · change -twist (-a.v) a.u + twist (-a.v) a.u = 0; omega

instance : LinearOrder K := LinearOrder.lift' (fun a : K => toLex (a.v, a.u)) (by
  intro a b h
  change (a.v, a.u) = (b.v, b.u) at h
  exact eqK (congrArg Prod.fst h) (congrArg Prod.snd h))

private lemma rightMono (c : K) : StrictMono (fun x : K => x * c) := by
  intro a b h
  change toLex (a.v, a.u) < toLex (b.v, b.u) at h
  change toLex (a.v + c.v, a.u + twist a.v c.u) < toLex (b.v + c.v, b.u + twist b.v c.u)
  rw [Prod.Lex.toLex_lt_toLex] at h ⊢
  rcases h with h | ⟨h,e⟩
  · exact Or.inl (by dsimp at *; omega)
  · right; dsimp at *; rw [h]; exact ⟨rfl, by omega⟩

private def p : K := ⟨1,-3⟩
private def q : K := ⟨1,-2⟩
private def m : K := ⟨2,0⟩
private def S : Finset K := {1, p, q, ⟨2,-1⟩, m}

open scoped Pointwise

set_option maxHeartbeats 3000000 in
theorem counter : ¬ (type_of% @OMA.S_mo_481946.main) := by
  intro allG
  rcases allG K rightMono S m (by decide) (by decide) (by decide) (by decide) (by decide) with h|h
  · have e := h p (Subgroup.subset_closure (show p ∈ S by decide)) q
      (Subgroup.subset_closure (show q ∈ S by decide))
    exact (by decide : p * q ≠ q * p) e
  · let A : Finset K := {1, p, q, ⟨2,-1⟩}
    have hA : S.erase m = A := by decide +kernel
    rw [hA] at h
    let D : Finset K := {⟨4,-1⟩, ⟨4,0⟩}
    have cover : S*S ⊆ (A*A) ∪ D := by
      intro x hx
      rcases Finset.mem_mul.mp hx with ⟨a, ha, b, hb, rfl⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
      have prod (a b : K) (ha : a ∈ A) (hb : b ∈ A) {z : K} (e : a*b=z) : z ∈ A*A ∪ D :=
        Finset.mem_union_left _ (Finset.mem_mul.mpr ⟨a,ha,b,hb,e⟩)
      rcases ha with rfl|rfl|rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl|rfl|rfl
      · exact prod (1 : K) (1 : K) (by decide) (by decide) rfl
      · exact prod p (1 : K) (by decide) (by decide) rfl
      · exact prod q (1 : K) (by decide) (by decide) rfl
      · exact prod (⟨2,-1⟩ : K) (1 : K) (by decide) (by decide) rfl
      · exact prod q q (by decide) (by decide) rfl
      · exact prod p (1 : K) (by decide) (by decide) rfl
      · exact prod q q (by decide) (by decide) rfl
      · exact prod (⟨2,-1⟩ : K) (1 : K) (by decide) (by decide) rfl
      · exact prod p (⟨2,-1⟩ : K) (by decide) (by decide) rfl
      · exact prod (⟨2,-1⟩ : K) q (by decide) (by decide) rfl
      · exact prod q (1 : K) (by decide) (by decide) rfl
      · exact prod q p (by decide) (by decide) rfl
      · exact prod q q (by decide) (by decide) rfl
      · exact prod q (⟨2,-1⟩ : K) (by decide) (by decide) rfl
      · exact prod p (⟨2,-1⟩ : K) (by decide) (by decide) rfl
      · exact prod (⟨2,-1⟩ : K) (1 : K) (by decide) (by decide) rfl
      · exact prod (⟨2,-1⟩ : K) p (by decide) (by decide) rfl
      · exact prod (⟨2,-1⟩ : K) q (by decide) (by decide) rfl
      · exact prod (⟨2,-1⟩ : K) (⟨2,-1⟩ : K) (by decide) (by decide) rfl
      · exact Finset.mem_union_right _ (by decide)
      · exact prod q q (by decide) (by decide) rfl
      · exact prod (⟨2,-1⟩ : K) q (by decide) (by decide) rfl
      · exact prod p (⟨2,-1⟩ : K) (by decide) (by decide) rfl
      · exact Finset.mem_union_right _ (by decide)
      · exact Finset.mem_union_right _ (by decide)
    have bound := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
    have hd : D.card = 2 := by decide +kernel
    omega

end Klein481946

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481946.main) := Klein481946.counter
