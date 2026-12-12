import OMAStatements.S_mo_140431
import Mathlib

/-!
A chain of normal subgroups is equivalent to a sequence of compatible maps onto
one group. The two index-two subgroups must both surject onto that group. The
common quotient accounts for the equal-index condition, including infinite index.
If the virtual automorphism extends to the whole free group, a product of odd-order
separating quotients gives such a chain for every length and radius.
-/

namespace OMA.R_mo_140431_R1

open Function

private abbrev F (d : ℕ) := FreeGroup (Fin d)

private def Extends {d : ℕ} {H K : Subgroup (F d)} (τ : H ≃* K) : Prop :=
  ∃ α : F d ≃* F d, ∀ x : H, α x.1 = (τ x).1

private def Chain {d : ℕ} {H K : Subgroup (F d)} (τ : H ≃* K) (r n : ℕ) : Prop :=
  ∃ N : Fin n → Subgroup (F d), (∀ i, (N i).Normal) ∧
    (∀ i j, Cardinal.mk (F d ⧸ N i) = Cardinal.mk (F d ⧸ N j)) ∧
    (∀ i x, x ∈ N i → x.norm ≤ r → x = 1) ∧
    (∀ i, ¬ N i ≤ H ∧ ¬ N i ≤ K) ∧
    (∀ i j, j.val = i.val + 1 → ((N i).subgroupOf H).map τ.toMonoidHom = (N j).subgroupOf K)

private def CommonQuotient {d : ℕ} {H K : Subgroup (F d)} (τ : H ≃* K) (r n : ℕ) : Prop :=
  ∃ (Q : Type) (_ : Group Q) (f : Fin n → F d →* Q),
    (∀ i, Surjective ((f i).comp H.subtype) ∧ Surjective ((f i).comp K.subtype)) ∧
    (∀ i x, (f i) x = 1 → x.norm ≤ r → x = 1) ∧
    (∀ i j, j.val = i.val + 1 → ∀ x : H, f i x.1 = f j (τ x).1)

private theorem restriction_surjective {G Q : Type} [Group G] [Group Q]
    (H : Subgroup G) (hH : H.index = 2) (f : G →* Q) (hf : Surjective f)
    (hout : ¬ f.ker ≤ H) : Surjective (f.comp H.subtype) := by
  classical
  have hex : ∃ a ∈ f.ker, a ∉ H := by
    by_contra hn
    exact hout (fun a ha => by_contra fun hna => hn ⟨a, ha, hna⟩)
  obtain ⟨a, ha, hna⟩ := hex
  intro q
  obtain ⟨x, rfl⟩ := hf q
  by_cases hx : x ∈ H
  · exact ⟨⟨x, hx⟩, rfl⟩
  · have hxa := (H.mul_mem_iff_of_index_two hH).mpr (iff_of_false hx hna)
    exact ⟨⟨x * a, hxa⟩, by simpa [MonoidHom.mem_ker.mp ha]⟩

private theorem kernel_not_le {G Q : Type} [Group G] [Group Q]
    (H : Subgroup G) (hH : H.index = 2) (f : G →* Q)
    (hf : Surjective (f.comp H.subtype)) : ¬ f.ker ≤ H := by
  obtain ⟨a, ha, _⟩ := H.index_eq_two_iff_exists_notMem_and.mp hH
  obtain ⟨x, hx⟩ := hf (f a)
  change f x.1 = f a at hx
  intro hk
  have he : a * x.1⁻¹ ∈ f.ker := by simp [hx]
  exact ha (by simpa using H.mul_mem (hk he) x.2)

private theorem equal_kernel_glue {G Q R : Type} [Group G] [Group Q] [Group R]
    (f : G →* Q) (g : G →* R) (hf : Surjective f) (hg : Surjective g)
    (hk : f.ker = g.ker) : ∃ e : Q ≃* R, ∀ x, e (f x) = g x := by
  let ef := QuotientGroup.quotientKerEquivOfSurjective f hf
  let eg := QuotientGroup.quotientKerEquivOfSurjective g hg
  let mid := QuotientGroup.quotientMulEquivOfEq hk
  refine ⟨ef.symm.trans (mid.trans eg), ?_⟩
  intro x
  change eg (mid (ef.symm (f x))) = g x
  have hfx : ef (QuotientGroup.mk x) = f x := rfl
  rw [← hfx, ef.symm_apply_apply]
  exact rfl

private theorem common_of_chain {d r n : ℕ} {H K : Subgroup (F d)} (τ : H ≃* K)
    (hH : H.index = 2) (hK : K.index = 2) (hc : Chain τ r n) : CommonQuotient τ r n := by
  classical
  obtain ⟨N, hN, _, hshort, hout, hchain⟩ := hc
  cases n with
  | zero =>
    refine ⟨PUnit, inferInstance, fun i => i.elim0, ?_, ?_, ?_⟩ <;> intro i <;> exact i.elim0
  | succ n =>
    letI (i : Fin (n + 1)) : (N i).Normal := hN i
    let Q (i : Fin (n + 1)) := F d ⧸ N i
    let q (i : Fin (n + 1)) : F d →* Q i := QuotientGroup.mk' (N i)
    have hq (i : Fin (n + 1)) : (q i).ker = N i := QuotientGroup.ker_mk' _
    have hmem (i : Fin (n + 1)) (x : F d) : q i x = 1 ↔ x ∈ N i := by
      have he := congrArg (fun S : Subgroup (F d) => x ∈ S) (hq i)
      exact MonoidHom.mem_ker.symm.trans (Iff.of_eq he)
    have hh (i : Fin (n + 1)) : Surjective ((q i).comp H.subtype) :=
      restriction_surjective H hH (q i) (QuotientGroup.mk'_surjective _) (by simpa only [hq i] using (hout i).1)
    have hk (i : Fin (n + 1)) : Surjective ((q i).comp K.subtype) :=
      restriction_surjective K hK (q i) (QuotientGroup.mk'_surjective _) (by simpa only [hq i] using (hout i).2)
    have hedge (i : Fin n) : ∃ e : Q i.castSucc ≃* Q i.succ,
        ∀ x : H, e (q i.castSucc x.1) = q i.succ (τ x).1 := by
      let f := (q i.castSucc).comp H.subtype
      let g := ((q i.succ).comp K.subtype).comp τ.toMonoidHom
      refine equal_kernel_glue f g (hh _) ((hk _).comp τ.surjective) ?_
      ext x
      change (q i.castSucc) x.1 = 1 ↔ (q i.succ) (τ x).1 = 1
      rw [hmem, hmem]
      have he := hchain i.castSucc i.succ rfl
      constructor
      · intro hx
        change τ x ∈ (N i.succ).subgroupOf K
        rw [← he]
        exact ⟨x, hx, rfl⟩
      · intro hx
        change τ x ∈ (N i.succ).subgroupOf K at hx
        rw [← he] at hx
        obtain ⟨y, hy, hyx⟩ := hx
        exact (τ.injective hyx) ▸ hy
    choose e he using hedge
    let transport : (i : Fin (n + 1)) → Q i ≃* Q 0 :=
      Fin.induction (MulEquiv.refl _) (fun i p => (e i).symm.trans p)
    let f (i : Fin (n + 1)) := (transport i).toMonoidHom.comp (q i)
    refine ⟨Q 0, inferInstance, f, fun i => ⟨(transport i).surjective.comp (hh i),
      (transport i).surjective.comp (hk i)⟩, ?_, ?_⟩
    · intro i x hx hl
      exact hshort i x ((hmem i x).mp ((transport i).injective
        (hx.trans (map_one (transport i)).symm))) hl
    · intro i j hij x
      have hi : i.val < n := by omega
      let a : Fin n := ⟨i.val, hi⟩
      have hia : i = a.castSucc := Fin.ext rfl
      have hja : j = a.succ := Fin.ext hij
      rw [hia, hja]
      change transport a.castSucc (q a.castSucc x.1) = transport a.succ (q a.succ (τ x).1)
      rw [← he a x]
      simp [transport, Fin.induction_succ]

private theorem chain_of_common {d r n : ℕ} {H K : Subgroup (F d)} (τ : H ≃* K)
    (hH : H.index = 2) (hK : K.index = 2) (hc : CommonQuotient τ r n) : Chain τ r n := by
  obtain ⟨Q, _, f, honto, hshort, hnext⟩ := hc
  have he (i : Fin n) : Cardinal.mk (F d ⧸ (f i).ker) = Cardinal.mk Q :=
    Cardinal.mk_congr (QuotientGroup.quotientKerEquivOfSurjective (f i)
      (fun q => let ⟨x, hx⟩ := (honto i).1 q; ⟨x.1, hx⟩)).toEquiv
  refine ⟨fun i => (f i).ker, fun _ => inferInstance, fun i j => (he i).trans (he j).symm,
    hshort, fun i => ⟨kernel_not_le H hH (f i) (honto i).1, kernel_not_le K hK (f i) (honto i).2⟩, ?_⟩
  intro i j hij
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hnext i j hij x).symm.trans hx
  · intro hy
    refine ⟨τ.symm y, ?_, τ.apply_symm_apply y⟩
    change f i (τ.symm y).1 = 1
    rwa [hnext i j hij, τ.apply_symm_apply]

/-- The equal-index kernel formulation and the common quotient formulation agree
for every radius and length. Neither direction requires the quotient to be finite. -/
private theorem chain_iff_common {d r n : ℕ} {H K : Subgroup (F d)} (τ : H ≃* K)
    (hH : H.index = 2) (hK : K.index = 2) : Chain τ r n ↔ CommonQuotient τ r n :=
  ⟨common_of_chain τ hH hK, chain_of_common τ hH hK⟩

private theorem finite_ball {d : ℕ} (r : ℕ) : {x : F d | x.norm ≤ r}.Finite := by
  classical
  have h := (List.finite_length_le (Fin d × Bool) r).image (FreeGroup.mk (α := Fin d))
  apply h.subset
  intro x hx
  exact ⟨x.toWord, hx, FreeGroup.mk_toWord⟩

private theorem odd_image_restriction {G Q : Type} [Group G] [Group Q]
    (hQ : Odd (Nat.card Q)) (φ : G →* Q) (H : Subgroup G) (hH : H.index = 2) :
    Surjective (φ.rangeRestrict.comp H.subtype) := by
  obtain ⟨k, hk⟩ := hQ
  rintro ⟨q, x, rfl⟩
  refine ⟨⟨(x ^ (k + 1)) ^ 2, H.sq_mem_of_index_two hH _⟩, Subtype.ext ?_⟩
  change φ ((x ^ (k + 1)) ^ 2) = φ x
  have he : (k + 1) * 2 = Nat.card Q + 1 := by omega
  rw [← pow_mul, he, map_pow, pow_succ, pow_card_eq_one', one_mul]

private def inverseIterate {G : Type} [Group G] (α : G ≃* G) : ℕ → G ≃* G
  | 0 => MulEquiv.refl G
  | n + 1 => α.symm.trans (inverseIterate α n)

private theorem extendable_common {d r n : ℕ} {H K : Subgroup (F d)} (τ : H ≃* K)
    (hH : H.index = 2) (hK : K.index = 2)
    (hres : ∀ (d : ℕ) (x : F d), x ≠ 1 →
      ∃ (Q : Type) (_ : Group Q), Finite Q ∧ Odd (Nat.card Q) ∧ ∃ f : F d →* Q, f x ≠ 1)
    (hext : Extends τ) :
    CommonQuotient τ r n := by
  classical
  obtain ⟨α, hα⟩ := hext
  let B := {x : F d // x.norm ≤ r ∧ x ≠ 1}
  letI : Finite B := ((finite_ball (d := d) r).subset (by intro x hx; exact hx.1)).to_subtype
  let I := Fin n × B
  letI : Fintype I := Fintype.ofFinite I
  have hsep (i : I) := hres d (inverseIterate α i.1.val i.2.val)
    (fun h => i.2.property.2 ((inverseIterate α i.1.val).injective (h.trans (map_one _).symm)))
  choose Q inst hf ho ψ hψ using hsep
  letI (i : I) : Group (Q i) := inst i
  let φ : F d →* (∀ i, Q i) := MonoidHom.pi ψ
  have hprod (s : Finset I) : Odd (∏ i ∈ s, Nat.card (Q i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (ho i).mul ih
  have hodd : Odd (Nat.card (∀ i, Q i)) := by
    rw [Nat.card_pi]
    exact hprod Finset.univ
  let fi (i : Fin n) := φ.comp (inverseIterate α i.val).toMonoidHom
  have hrange (i : Fin n) : (fi i).range = φ.range := by
    ext q
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨inverseIterate α i.val x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(inverseIterate α i.val).symm x, by simp [fi]⟩
  let f (i : Fin n) := ((MulEquiv.subgroupCongr (hrange i)).toMonoidHom).comp (fi i).rangeRestrict
  have hval (i : Fin n) (x : F d) : (f i x).val = φ (inverseIterate α i.val x) := rfl
  refine ⟨φ.range, inferInstance, f, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(MulEquiv.subgroupCongr (hrange i)).surjective.comp (odd_image_restriction hodd (fi i) H hH),
      (MulEquiv.subgroupCongr (hrange i)).surjective.comp (odd_image_restriction hodd (fi i) K hK)⟩
  · intro i x hx hl
    by_contra hn
    let a : I := ⟨i, ⟨x, hl, hn⟩⟩
    have hh := congrArg (fun z : φ.range => z.val a) hx
    exact hψ a hh
  · intro i j hij x
    apply Subtype.ext
    rw [hval, hval, hij, inverseIterate]
    simp [← hα x]

/-- Pointwise odd-order residual finiteness for finite-rank free groups, a consequence
of residual 3-finiteness. The separating group may depend on the element. -/
def H1 : Prop := ∀ (d : ℕ) (x : F d), x ≠ 1 →
  ∃ (Q : Type) (_ : Group Q), Finite Q ∧ Odd (Nat.card Q) ∧ ∃ f : F d →* Q, f x ≠ 1

/-- Only genuinely partial isomorphisms remain. Their needed finite chains are
specified by compatible epimorphisms from the two index-two subgroups. -/
def H2 : Prop := ∀ (d : ℕ) (H K : Subgroup (F d)), H.index = 2 → K.index = 2 →
  ∀ τ : H ≃* K, ¬ Extends τ → ∀ r n, CommonQuotient τ r n

theorem main : H1 → H2 → type_of% @OMA.S_mo_140431.main := by
  intro hres hpartial d H K hH hK τ r n
  apply (chain_iff_common τ hH hK).2
  by_cases h : Extends τ
  · exact extendable_common τ hH hK hres h
  · exact hpartial d H K hH hK τ h r n

end OMA.R_mo_140431_R1
