import OMAReductions.R_arxiv_2309_16252_R3_H1_R1

-- Reduction arxiv-2309.16252.R3.H1.R1.H2.R1 of step arxiv-2309.16252.R3.H1.R1.H2
-- Credit: @AvPrince26

namespace OMA.R_arxiv_2309_16252_R3_H1_R1_H2_R1

open Function
open scoped Pointwise commutatorElement

/- The simple quotients see the whole group up to its center. In this case
the group is a central product of quasisimple groups. The bound is suggested
by Corollary 2 of Liebeck, O'Brien, Shalev and Tiep on quasisimple groups. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], commutator G = ⊤ →
    (∀ x : G, (∀ (S : Type) [Group S] [IsSimpleGroup S] (p : G →* S),
      Surjective p → p x = 1) → x ∈ Subgroup.center G) →
    ∀ x : G, x ∈ commutatorSet G ^ 2

/- Only the part invisible to all simple quotients is used in the first
slot. Theorem 1.7 of Nikolov and Segal (Annals, 2007) implies this with c = 1.
Here we only ask to cover a fixed positive fraction of the relative subgroup. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ k c : ℕ, ∀ (G : Type) [Group G] [Finite G],
    commutator G = ⊤ →
    (∃ s : Finset G, s.card ≤ d ∧ Subgroup.closure (s : Set G) = ⊤) →
    ∀ N : Subgroup G, N.Normal →
    (∀ (S : Type) [Group S] [IsSimpleGroup S] (p : G →* S), Surjective p → N ≤ p.ker) →
    Nat.card (⁅N, (⊤ : Subgroup G)⁆ : Subgroup G) ≤
      c * ((Set.range fun t : N × G => ⁅t.1.val, t.2⁆) ^ k).ncard

variable {G : Type} [Group G]

/-- Multiply distinct coset representatives by the same subset of the kernel.
No choice of representatives compatible with multiplication is required. -/
lemma translate_count [Finite G] (L : Subgroup G) [L.Normal] (X Y : Set G)
    (hX : ∀ a : G ⧸ L, ∃ x ∈ X, QuotientGroup.mk' L x = a)
    (hY : Y ⊆ (L : Set G)) :
    Nat.card (G ⧸ L) * Y.ncard ≤ (X * Y).ncard := by
  choose r hr eq using hX
  let F : (G ⧸ L) × Y → ↥(X * Y) :=
    fun t => ⟨r t.1 * t.2.val, Set.mul_mem_mul (hr t.1) t.2.property⟩
  have recover (a : G ⧸ L) (y : Y) : QuotientGroup.mk' L (F (a,y)).val = a := by
    have hy : y.val ∈ (QuotientGroup.mk' L).ker := by
      rw [QuotientGroup.ker_mk']
      exact hY y.property
    change QuotientGroup.mk' L (r a * y.val) = a
    rw [map_mul, eq, MonoidHom.mem_ker.mp hy, mul_one]
  have inj : Injective F := by
    rintro ⟨a, y⟩ ⟨b, z⟩ h
    have hab : a = b := by rw [← recover a y, h, recover]
    subst b
    have hz : y.val = z.val := mul_left_cancel (show r a * y.val = r a * z.val from
      congrArg Subtype.val h)
    rw [Subtype.ext hz]
  simpa only [Nat.card_prod, Nat.card_coe_set_eq] using Nat.card_le_card_of_injective F inj

lemma relative_mem (N : Subgroup G) (k : ℕ) :
    ((Set.range fun t : N × G => ⁅t.1.val, t.2⁆) ^ k) ⊆
      ((⁅N, (⊤ : Subgroup G)⁆ : Subgroup G) : Set G) := by
  induction k with
  | zero =>
    rw [pow_zero]
    rintro _ (rfl : _ = (1 : G))
    exact Subgroup.one_mem _
  | succ k ih =>
    rw [pow_succ]
    rintro _ ⟨x, hx, _, ⟨⟨y,z⟩, rfl⟩, rfl⟩
    exact Subgroup.mul_mem _ (ih hx)
      (Subgroup.commutator_mem_commutator y.property (Subgroup.mem_top z))

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R3_H1_R1.H2 := by
  intro simple relative d hd
  obtain ⟨k, c, bound⟩ := relative d hd
  refine ⟨2 + k, c, ?_⟩
  intro G _ _ perfect gen
  let N : Subgroup G :=
    { carrier := {x | ∀ (S : Type) [Group S] [IsSimpleGroup S] (p : G →* S),
                        Surjective p → p x = 1}
      one_mem' := by intro S s t p hp; exact map_one p
      mul_mem' := by
        intro x y hx hy S s t p hp
        rw [map_mul, hx S p hp, hy S p hp, one_mul]
      inv_mem' := by
        intro x hx S s t p hp
        rw [map_inv, hx S p hp, inv_one] }
  have normal : N.Normal := by
    constructor
    intro x hx g S s t p hp
    rw [map_mul, map_mul, hx S p hp, map_inv, mul_one, mul_inv_cancel]
  have invisible (S : Type) [Group S] [IsSimpleGroup S] (p : G →* S)
      (hp : Surjective p) : N ≤ p.ker :=
    fun _ hx => MonoidHom.mem_ker.mpr (hx S p hp)
  let L := ⁅N, (⊤ : Subgroup G)⁆
  let q := QuotientGroup.mk' L
  have onto : Surjective q := QuotientGroup.mk'_surjective L
  have pq : commutator (G ⧸ L) = ⊤ := by
    have h := map_commutator_eq G q
    rw [perfect, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr onto,
      ← commutator_def] at h
    exact h.symm
  have central (u : G ⧸ L)
      (hu : ∀ (S : Type) [Group S] [IsSimpleGroup S] (p : (G ⧸ L) →* S),
        Surjective p → p u = 1) : u ∈ Subgroup.center (G ⧸ L) := by
    obtain ⟨x, rfl⟩ := onto u
    have hx : x ∈ N := by
      intro S s t p hp
      have incl : L ≤ p.ker :=
        (Subgroup.commutator_le_left N ⊤).trans (invisible S p hp)
      let r := QuotientGroup.lift L p incl
      have hr : Surjective r := by
        intro v
        obtain ⟨y, rfl⟩ := hp v
        exact ⟨q y, rfl⟩
      exact hu S r hr
    apply Subgroup.mem_center_iff.mpr
    intro v
    obtain ⟨y, rfl⟩ := onto v
    have hxy : ⁅x, y⁆ ∈ q.ker := by
      rw [show q.ker = L from QuotientGroup.ker_mk' L]
      exact Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)
    have h := MonoidHom.mem_ker.mp hxy
    rw [map_commutatorElement] at h
    exact (commutatorElement_eq_one_iff_mul_comm.mp h).symm
  let Y := (Set.range fun t : N × G => ⁅t.1.val, t.2⁆) ^ k
  have cover (u : G ⧸ L) : ∃ x ∈ commutatorSet G ^ 2, q x = u := by
    have hu := simple _ pq central u
    rw [← OMA.R_arxiv_2309_16252_R3_H1_R1.lift_product q onto] at hu
    exact hu
  have sub : Y ⊆ commutatorSet G ^ k := by
    apply Set.pow_subset_pow_left
    rintro _ ⟨⟨x,y⟩, rfl⟩
    exact ⟨x.val, y, rfl⟩
  have inclusion : (commutatorSet G ^ 2) * Y ⊆ commutatorSet G ^ (2 + k) := by
    rw [pow_add]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact Set.mul_mem_mul hx (sub hy)
  calc
    Nat.card G = Nat.card (G ⧸ L) * Nat.card L :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup L
    _ ≤ Nat.card (G ⧸ L) * (c * Y.ncard) :=
      Nat.mul_le_mul_left _ (bound G perfect gen N normal invisible)
    _ = c * (Nat.card (G ⧸ L) * Y.ncard) := Nat.mul_left_comm _ _ _
    _ ≤ c * (commutatorSet G ^ (2 + k)).ncard :=
      Nat.mul_le_mul_left _ ((translate_count L _ Y cover (relative_mem N k)).trans
        (Set.ncard_le_ncard inclusion))

end OMA.R_arxiv_2309_16252_R3_H1_R1_H2_R1
