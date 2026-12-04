import OMAStatements.S_mo_279388

namespace OMA.X_mo_279388

open SimpleGraph
open Walk
open OMA.S_mo_279388

lemma append_without_reverse {V : Type} {T : SimpleGraph V} (ht : T.IsTree)
    {u v w : V} {p : T.Walk u v} {q : T.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath) (hpn : ¬p.Nil) (hqn : ¬q.Nil)
    (h : p.penultimate ≠ q.snd) : (p.append q).IsPath := by
  rw [ht.isAcyclic.isPath_iff_isChain, edges_append]
  apply List.IsChain.append
    ((ht.isAcyclic.isPath_iff_isChain _).mp hp)
    ((ht.isAcyclic.isPath_iff_isChain _).mp hq)
  intro e he f hf
  rw [List.getLast?_eq_some_getLast (edges_eq_nil.not.mpr hpn),
    getLast_edges_eq_mk_penultimate_end] at he
  rw [List.head?_eq_some_head (edges_eq_nil.not.mpr hqn), head_edges_eq_mk_start_snd] at hf
  have heq : e = s(p.penultimate, v) := by simpa [eq_comm] using he
  have hfq : f = s(v, q.snd) := by simpa [eq_comm] using hf
  rw [heq, hfq]
  intro heq'
  rcases Sym2.eq_iff.mp heq' with ⟨h₁, h₂⟩ | ⟨h₁, _⟩
  · exact h (h₁.trans h₂)
  · exact h h₁

lemma finite_order_fixed {H V : Type} [Group H] [MulAction H V] {T : SimpleGraph V}
    (ht : T.IsTree)
    (ha : ∀ (g : H) (u v : V), T.Adj u v → T.Adj (g • u) (g • v))
    (hinv : ∀ (g : H) (u v : V), T.Adj u v → ¬ (g • u = v ∧ g • v = u))
    (g : H) (m : ℕ) (hm : g ^ (m + 1) = 1) : ∃ v : V, g • v = v := by
  classical
  obtain ⟨x⟩ := ht.connected.nonempty
  have hex : ∃ n : ℕ, ∃ v : V, T.dist v (g • v) = n := ⟨_, x, rfl⟩
  obtain ⟨v, hv⟩ := Nat.find_spec hex
  have hmin (u : V) : T.dist v (g • v) ≤ T.dist u (g • u) := by
    rw [hv]
    exact Nat.find_min' hex ⟨u, rfl⟩
  by_cases he : g • v = v
  · exact ⟨v, he⟩
  obtain ⟨p, hp, hlen⟩ := ht.connected.exists_path_of_dist v (g • v)
  have hpn : ¬p.Nil := not_nil_of_ne (fun h => he h.symm)
  have hpos : 0 < p.length := not_nil_iff_lt_length.mp hpn
  have hturn : p.penultimate ≠ g • p.snd := by
    intro h
    by_cases h₁ : p.length = 1
    · have hs : p.snd = g • v := by
        change p.getVert 1 = g • v
        rw [← h₁, getVert_length]
      have hp' : p.penultimate = v := by
        change p.getVert (p.length - 1) = v
        simp [h₁]
      have adj := p.adj_snd hpn
      rw [hs] at adj h
      exact hinv g v (g • v) adj ⟨rfl, (hp'.symm.trans h).symm⟩
    · have hsub : p.length - 2 + 1 = p.length - 1 := by omega
      have he' : p.tail.getVert (p.length - 2) = g • p.snd := by
        rw [getVert_tail, hsub]
        exact h
      let q : T.Walk p.snd (g • p.snd) := (p.tail.take (p.length - 2)).copy rfl he'
      have hl : q.length ≤ p.length - 2 := by
        change ((p.tail.take (p.length - 2)).copy rfl he').length ≤ _
        rw [length_copy, take_length]
        exact min_le_left _ _
      have hbound := (hmin p.snd).trans ((SimpleGraph.dist_le q).trans hl)
      omega
  let σ : T →g T := ⟨fun u => g • u, fun h => ha g _ _ h⟩
  have hσ : Function.Injective σ := MulAction.injective g
  have hlong (n : ℕ) : ∃ q : T.Walk v ((g ^ (n + 1)) • v),
      q.IsPath ∧ q.length = p.length * (n + 1) ∧ q.snd = p.snd := by
    induction n with
    | zero =>
      let q : T.Walk v ((g ^ (0 + 1)) • v) := p.copy rfl (by rw [Nat.zero_add, pow_one])
      exact ⟨q, by simpa [q] using hp, by simp [q],
        by simp [q, Walk.snd]⟩
    | succ n ih =>
      obtain ⟨u, hu, hlu, hsu⟩ := ih
      let u' := u.map σ
      have hu' : u'.IsPath := (isPath_map_iff_of_injective hσ).mpr hu
      have hlen' : u'.length = p.length * (n + 1) := by simpa [u'] using hlu
      have hn' : ¬u'.Nil :=
        not_nil_iff_lt_length.mpr (hlen' ▸ Nat.mul_pos hpos (Nat.succ_pos _))
      have hs' : u'.snd = g • p.snd := by
        change (u.map σ).getVert 1 = _
        rw [getVert_map]
        exact congrArg (fun a : V => g • a) hsu
      have hpath : (p.append u').IsPath := append_without_reverse ht hp hu' hpn hn'
        (by rwa [hs'])
      have he' : σ ((g ^ (n + 1)) • v) = (g ^ (n + 1 + 1)) • v := by
        change g • ((g ^ (n + 1)) • v) = _
        rw [← mul_smul, ← pow_succ']
      let q := (p.append u').copy rfl he'
      refine ⟨q, by simpa [q] using hpath, ?_, ?_⟩
      · change ((p.append u').copy rfl he').length = _
        simp only [length_copy, length_append, hlen', Nat.mul_add, Nat.mul_one]
        omega
      · change ((p.append u').copy rfl he').getVert 1 = p.getVert 1
        rw [getVert_copy, getVert_append', if_pos (by omega)]
  obtain ⟨q, hq, hql, _⟩ := hlong m
  have hqnil : q.Nil := hq.nil_iff_eq.mpr (by rw [hm, one_smul])
  have hql0 := length_eq_zero_iff.mpr hqnil
  have hqpos : 0 < p.length * (m + 1) := Nat.mul_pos hpos (Nat.succ_pos m)
  exact ((Nat.ne_of_gt hqpos) (hql.symm.trans hql0)).elim

abbrev CyclicFive := Multiplicative (ZMod 5)

def generator : CyclicFive := Multiplicative.ofAdd 1

lemma cyclicFive_FA : HasFA CyclicFive := by
  intro V T act ht ha hinv
  let _ : MulAction CyclicFive V := act
  have hg : generator ^ (4 + 1) = 1 := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow]
    change (5 : ℕ) • (1 : ZMod 5) = 0
    decide
  obtain ⟨v, hv⟩ := finite_order_fixed ht ha hinv generator 4 hg
  refine ⟨v, fun h => ?_⟩
  have hh : generator ^ h.toAdd.val = h := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow]
    simp [generator, nsmul_eq_mul]
  have hp (n : ℕ) : generator ^ n • v = v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ih, hv]
  rw [← hh]
  exact hp _

def twist : (⊤ : Subgroup CyclicFive) ≃* (⊤ : Subgroup CyclicFive) where
  toFun x := ⟨Multiplicative.ofAdd (2 * x.1.toAdd), Subgroup.mem_top _⟩
  invFun x := ⟨Multiplicative.ofAdd (3 * x.1.toAdd), Subgroup.mem_top _⟩
  left_inv x := by
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    change 3 * (2 * x.1.toAdd) = x.1.toAdd
    rw [← mul_assoc, show (3 : ZMod 5) * 2 = 1 by decide, one_mul]
  right_inv x := by
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    change 2 * (3 * x.1.toAdd) = x.1.toAdd
    rw [← mul_assoc, show (2 : ZMod 5) * 3 = 1 by decide, one_mul]
  map_mul' x y := by
    apply Subtype.ext
    apply Multiplicative.toAdd.injective
    change 2 * (x.1.toAdd + y.1.toAdd) = 2 * x.1.toAdd + 2 * y.1.toAdd
    exact mul_add 2 _ _

lemma twist_ne (x : (⊤ : Subgroup CyclicFive)) (hx : x.1 = generator) :
    (twist x : CyclicFive) ≠ (twist.symm x : CyclicFive) := by
  intro h
  have hh := congrArg Multiplicative.toAdd h
  change 2 * x.1.toAdd = 3 * x.1.toAdd at hh
  rw [hx] at hh
  exact (by decide : (2 : ZMod 5) * 1 ≠ 3 * 1) hh

open HNNExtension

def reverseHom {H : Type} [Group H] {A B : Subgroup H} (φ : A ≃* B) :
    HNNExtension H A B φ →* HNNExtension H B A φ.symm :=
  lift of t⁻¹ (fun a => inv_t_mul_of (φ := φ.symm) a)

lemma reverseHom_of {H : Type} [Group H] {A B : Subgroup H} (φ : A ≃* B) (x : H) :
    reverseHom φ (of x) = of x := by
  unfold reverseHom
  exact lift_of (φ := φ) _ _ _ x

lemma reverseHom_t {H : Type} [Group H] {A B : Subgroup H} (φ : A ≃* B) :
    reverseHom φ t = t⁻¹ := by
  unfold reverseHom
  exact lift_t (φ := φ) _ _ _

lemma reverseHom_comp {H : Type} [Group H] {A B : Subgroup H} (φ : A ≃* B) :
    (reverseHom φ.symm).comp (reverseHom φ) = MonoidHom.id _ := by
  apply HNNExtension.hom_ext
  · apply MonoidHom.ext
    intro x
    change reverseHom φ.symm (reverseHom φ (of x)) = of x
    rw [reverseHom_of, reverseHom_of]
  · change reverseHom φ.symm (reverseHom φ t) = t
    rw [reverseHom_t, map_inv, reverseHom_t, inv_inv]

def reverseIso {H : Type} [Group H] {A B : Subgroup H} (φ : A ≃* B) :
    HNNExtension H A B φ ≃* HNNExtension H B A φ.symm :=
  (reverseHom φ).toMulEquiv (reverseHom φ.symm) (reverseHom_comp φ) (reverseHom_comp φ.symm)

end OMA.X_mo_279388

open OMA.X_mo_279388 HNNExtension

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279388.main) := by
  intro h
  let A : Subgroup CyclicFive := ⊤
  let α := reverseIso twist
  obtain ⟨β, hβ, hβt⟩ := h CyclicFive cyclicFive_FA Set.univ
    (by simp) A A A A twist twist.symm α
  let γ := α.trans β.symm
  have hγ (x : CyclicFive) :
      γ (of x : HNNExtension CyclicFive A A twist) =
        (of x : HNNExtension CyclicFive A A twist.symm) := by
    change β.symm (α (of x)) = of x
    rw [← hβ x (Set.mem_univ _), β.symm_apply_apply]
  have hγt : γ (t : HNNExtension CyclicFive A A twist) =
      (t : HNNExtension CyclicFive A A twist.symm) := by
    change β.symm (α t) = t
    rw [← hβt, β.symm_apply_apply]
  let x : A := ⟨generator, Subgroup.mem_top _⟩
  have h₁ := congrArg γ (t_mul_of (φ := twist) x)
  simp only [map_mul, hγ, hγt] at h₁
  have h₂ := t_mul_of (φ := twist.symm) x
  exact twist_ne x rfl (of_injective twist.symm (mul_right_cancel (h₁.symm.trans h₂)))
