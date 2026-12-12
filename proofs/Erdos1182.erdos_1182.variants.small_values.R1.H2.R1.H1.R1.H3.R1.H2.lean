import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1

import Mathlib

/-! A ranked maximal triangle-free expansion induction for the order-ten
template of Brandt, Brinkmann and Harmuth. The mask comes from @physbuzz,
and the registered degree reduction from @KoaOkano (#13543). The
saturation-witness and saturated-parent arguments adapt BBHFinite in the
merged small_values.R2 reduction. The last-vertex normalization and the
score correspond to the row verifier used here. -/

namespace OrderTen.Canonical

open SimpleGraph Finset
open scoped Classical

def Found {k : ℕ} (G : SimpleGraph (Fin k)) : Prop :=
  ∃ f : Fin 10 ↪ Fin k, ∀ i j, i < j →
    (618970019714747783169716278 : ℕ).testBit (i.val*10+j.val) = false → ¬G.Adj (f i) (f j)

def Dominates {k : ℕ} (P : SimpleGraph (Fin k)) (S : Finset (Fin k)) : Prop :=
  ∀ v, v ∉ S → ∃ u ∈ S, P.Adj u v

def Saturated {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z

def expandedRel {k : ℕ} (P : SimpleGraph (Fin k)) (S : Finset (Fin k)) :
    Fin (k+1) → Fin (k+1) → Prop :=
  Fin.lastCases (Fin.lastCases False (fun j => j ∈ S))
    (fun i => Fin.lastCases (i ∈ S) (fun j => P.Adj i j ∧ ¬(i ∈ S ∧ j ∈ S)))

def expand {k : ℕ} (P : SimpleGraph (Fin k)) (S : Finset (Fin k)) : SimpleGraph (Fin (k+1)) where
  Adj := expandedRel P S
  symm := ⟨fun x y => by
    induction x using Fin.lastCases <;> induction y using Fin.lastCases <;>
      simp [expandedRel,P.adj_comm,and_comm]⟩
  loopless := ⟨fun x => by induction x using Fin.lastCases <;> simp [expandedRel]⟩

@[simp] theorem last_old {k} (P : SimpleGraph (Fin k)) (S : Finset (Fin k)) (i : Fin k) :
    (expand P S).Adj (Fin.last k) i.castSucc ↔ i ∈ S := by simp [expand,expandedRel]

@[simp] theorem old_old {k} (P : SimpleGraph (Fin k)) (S : Finset (Fin k)) (i j : Fin k) :
    (expand P S).Adj i.castSucc j.castSucc ↔ P.Adj i j ∧ ¬(i ∈ S ∧ j ∈ S) := by
  simp [expand,expandedRel]

/-- For order at most 19 each base-32 histogram digit is smaller than 32.
Within any fixed degree, the first smaller neighbor degree decides a
lexicographic comparison of the sorted neighbor degrees. -/
noncomputable def rank {k : ℕ} (G : SimpleGraph (Fin k)) (v : Fin k) : ℤ :=
  (G.degree v : ℤ) * (32 : ℤ)^20 -
    ∑ u, if G.Adj v u then (32 : ℤ)^(19 - G.degree u) else 0

theorem rank_iso {k l} {G : SimpleGraph (Fin k)} {H : SimpleGraph (Fin l)}
    (e : G ≃g H) (v : Fin k) : rank G v = rank H (e v) := by
  classical
  have sums : (∑ u : Fin k, if G.Adj v u then (32 : ℤ)^(19-G.degree u) else 0) =
      ∑ u : Fin l, if H.Adj (e v) u then (32 : ℤ)^(19-H.degree u) else 0 := by
    apply Fintype.sum_equiv e.toEquiv
    intro u
    change (if G.Adj v u then (32 : ℤ)^(19-G.degree u) else 0) =
      (if H.Adj (e v) (e u) then (32 : ℤ)^(19-H.degree (e u)) else 0)
    rw [e.map_rel_iff,e.degree_eq u]
  unfold rank
  rw [sums,e.degree_eq v]

private theorem pushFound {k l} {G : SimpleGraph (Fin k)} {H : SimpleGraph (Fin l)}
    (e : Fin k ↪ Fin l) (reflects : ∀ x y, H.Adj (e x) (e y) → G.Adj x y)
    (h : Found G) : Found H := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f.trans e,fun i j ij missing edge => hf i j ij missing (reflects _ _ edge)⟩

private theorem isoFound {k l} {G : SimpleGraph (Fin k)} {H : SimpleGraph (Fin l)}
    (e : G ≃g H) (h : Found G) : Found H :=
  pushFound e.toEquiv.toEmbedding (fun _ _ => e.map_rel_iff.mp) h

private theorem satIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (s : Saturated G) : Saturated H := by
  intro x y xy no
  obtain ⟨z,xz,yz⟩ := s (e.symm x) (e.symm y) (e.symm.injective.ne xy)
    (fun edge => no (e.symm.map_rel_iff.mp edge))
  exact ⟨e z, by simpa using e.map_rel_iff.mpr xz, by simpa using e.map_rel_iff.mpr yz⟩

private theorem saturated_of_maximal {V : Type*} [DecidableEq V] {P : SimpleGraph V}
    (hm : Maximal (fun D : SimpleGraph V => D.CliqueFree 3) P) : Saturated P := by
  intro i j ne no
  obtain ⟨s,hx,hy,ci,cj⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) hm ne no
  have hcard := ci.card_eq
  rw [Finset.card_insert_of_notMem hx] at hcard
  have one : s.card = 1 := by omega
  obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp one
  have iz : i ≠ z := by simpa using hx
  have jz : j ≠ z := by simpa using hy
  exact ⟨z,ci.1 (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) iz,
    cj.1 (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) jz⟩

/-- Delete the already selected last vertex. Adding edges back to make
the old graph maximal only introduces edges between its neighbors. -/
private theorem parent {k} (H : SimpleGraph (Fin (k+1))) (free : H.CliqueFree 3)
    (sat : Saturated H) (avoid : ¬Found H) :
    ∃ (P : SimpleGraph (Fin k)) (S : Finset (Fin k)),
      P.CliqueFree 3 ∧ Saturated P ∧ (¬Found P) ∧ Dominates P S ∧ H = expand P S := by
  classical
  let embed : Fin k ↪ Fin (k+1) := ⟨Fin.castSucc,Fin.castSucc_injective k⟩
  let B := H.comap embed
  have bfree : B.CliqueFree 3 := free.comap ⟨(SimpleGraph.Embedding.comap embed H).toCopy⟩
  let fam : Set (SimpleGraph (Fin k)) := {D | D.CliqueFree 3}
  obtain ⟨P,sub,hm⟩ := fam.toFinite.exists_le_maximal (show B ∈ fam from bfree)
  let S := Finset.univ.filter fun i : Fin k => H.Adj (Fin.last k) i.castSucc
  have mem (i : Fin k) : i ∈ S ↔ H.Adj (Fin.last k) i.castSucc := by simp [S]
  have dom : Dominates P S := by
    intro j nj
    obtain ⟨z,ez,jz⟩ := sat (Fin.last k) j.castSucc (Fin.castSucc_lt_last j).ne'
      (fun edge => nj ((mem j).mpr edge))
    revert ez jz
    refine Fin.lastCases ?_ (fun i h1 h2 => ?_) z
    · exact fun edge => (edge.ne rfl).elim
    · exact ⟨i,(mem i).mpr h1, sub (show B.Adj i j from h2.symm)⟩
  have old (i j : Fin k) :
      H.Adj i.castSucc j.castSucc ↔ P.Adj i j ∧ ¬(i ∈ S ∧ j ∈ S) := by
    constructor
    · intro h
      exact ⟨sub (show B.Adj i j from h),fun ⟨hi,hj⟩ =>
        H.isIndepSet_neighborSet_of_triangleFree free (Fin.last k) ((mem i).mp hi) ((mem j).mp hj) h.ne h⟩
    · rintro ⟨e,ns⟩
      by_contra no
      obtain ⟨z,iz,jz⟩ := sat i.castSucc j.castSucc ((Fin.castSucc_injective k).ne e.ne) no
      revert iz jz
      refine Fin.lastCases ?_ (fun l il jl => ?_) z
      · exact fun il jl => ns ⟨(mem i).mpr il.symm,(mem j).mpr jl.symm⟩
      · exact P.isIndepSet_neighborSet_of_triangleFree hm.1 l
          (sub (show B.Adj l i from il.symm)) (sub (show B.Adj l j from jl.symm)) e.ne e
  refine ⟨P,S,hm.1,saturated_of_maximal hm,fun h => avoid (pushFound embed
    (fun i j h => sub (show B.Adj i j from h)) h),dom,?_⟩
  ext x y
  induction x using Fin.lastCases with
  | last =>
    induction y using Fin.lastCases with
    | last => simp
    | cast j => simpa using (mem j).symm
  | cast i =>
    induction y using Fin.lastCases with
    | last => simpa only [H.adj_comm i.castSucc _,(expand P S).adj_comm i.castSucc _,last_old] using (mem i).symm
    | cast j => simpa only [old_old] using old i j

private def liftPerm {k} (e : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k+1)) where
  toFun := Fin.lastCases (Fin.last k) (fun i => (e i).castSucc)
  invFun := Fin.lastCases (Fin.last k) (fun i => (e.symm i).castSucc)
  left_inv := by intro x; induction x using Fin.lastCases <;> simp
  right_inv := by intro x; induction x using Fin.lastCases <;> simp

private def expandIso {k} {P Q : SimpleGraph (Fin k)} (e : P ≃g Q) (S : Finset (Fin k)) :
    expand P S ≃g expand Q (S.map e.toEquiv.toEmbedding) := by
  let f := liftPerm e.toEquiv
  have fL : f (Fin.last k) = Fin.last k := by simp [f,liftPerm]
  have fO (i : Fin k) : f i.castSucc = (e i).castSucc := by simp [f,liftPerm]
  have hit (i : Fin k) : e i ∈ S.map e.toEquiv.toEmbedding ↔ i ∈ S := Finset.mem_map' ..
  refine ⟨f,?_⟩
  intro x y
  induction x using Fin.lastCases with
  | last =>
    induction y using Fin.lastCases with
    | last => simp [fL]
    | cast j => simp only [fL,fO,last_old,hit]
  | cast i =>
    induction y using Fin.lastCases with
    | last =>
      rw [(expand Q _).adj_comm,(expand P _).adj_comm]
      simp only [fL,fO,last_old,hit]
    | cast j => simp only [fO,old_old,hit,e.map_rel_iff]

private theorem dominates_map {k} {P Q : SimpleGraph (Fin k)} (e : P ≃g Q)
    (S : Finset (Fin k)) (dom : Dominates P S) : Dominates Q (S.map e.toEquiv.toEmbedding) := by
  intro v out
  have notin : e.symm v ∉ S := fun hv => out (by simpa using Finset.mem_map_of_mem e.toEquiv.toEmbedding hv)
  obtain ⟨u,hit,edge⟩ := dom _ notin
  exact ⟨e u,Finset.mem_map_of_mem _ hit,by simpa using e.map_rel_iff.mpr edge⟩

abbrev RowArray := (k : ℕ) → Array (SimpleGraph (Fin k))

def Step (rows : RowArray) : Prop :=
  ∀ k, k < 19 → ∀ P ∈ (rows k).toList, ∀ S : Finset (Fin k), Dominates P S →
    Saturated (expand P S) →
    (∀ w, rank (expand P S) (Fin.last k) ≤ rank (expand P S) w) →
    Found (expand P S) ∨ ∃ Q ∈ (rows (k+1)).toList, Nonempty (expand P S ≃g Q)

def StepOnMaximal (rows : RowArray) : Prop :=
  ∀ k, k < 19 → ∀ P ∈ (rows k).toList, P.CliqueFree 3 → Saturated P →
    ∀ S : Finset (Fin k), Dominates P S → Saturated (expand P S) →
    (∀ w, rank (expand P S) (Fin.last k) ≤ rank (expand P S) w) →
    Found (expand P S) ∨ ∃ Q ∈ (rows (k+1)).toList, Nonempty (expand P S ≃g Q)

/-- Soundness of the complete row table, with canonical vertex choice
and arbitrary relabeling at every step. -/
theorem registered_of_maximal_rows (rows : RowArray) (initial : (rows 0).size ≠ 0)
    (terminal : (rows 19).size = 0) (step : StepOnMaximal rows) :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1.H2 := by
  classical
  have classify (k : ℕ) (bound : k ≤ 19) (H : SimpleGraph (Fin k))
      (free : H.CliqueFree 3) (sat : Saturated H) (avoid : ¬Found H) :
      ∃ Q ∈ (rows k).toList, Nonempty (H ≃g Q) := by
    induction k with
    | zero =>
      have nonemp : (rows 0).toList ≠ [] := by
        intro eq
        have len := congrArg List.length eq
        exact initial (by simpa using len)
      obtain ⟨Q,hQ⟩ := List.exists_mem_of_ne_nil _ nonemp
      exact ⟨Q,hQ,⟨⟨Equiv.refl _,fun {x y} => Fin.elim0 x⟩⟩⟩
    | succ k ih =>
      obtain ⟨v,_,hv⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (k+1))) (rank H)
        Finset.univ_nonempty
      let swap := Equiv.swap (Fin.last k) v
      let H0 := H.comap swap
      let σ : H0 ≃g H := ⟨swap,fun {_ _} => Iff.rfl⟩
      have lastV : σ (Fin.last k) = v := Equiv.swap_apply_left _ _
      have min0 (w) : rank H0 (Fin.last k) ≤ rank H0 w := by
        rw [rank_iso σ (Fin.last k),rank_iso σ w,lastV]
        exact hv _ (Finset.mem_univ _)
      have free0 : H0.CliqueFree 3 := free.comap ⟨σ.toEmbedding.toCopy⟩
      have sat0 : Saturated H0 := satIso σ.symm sat
      obtain ⟨P,S,pfree,psat,pbad,dom,eq⟩ := parent H0 free0 sat0 (fun h => avoid (isoFound σ h))
      obtain ⟨R,hR,⟨ρ⟩⟩ := ih (by omega) P pfree psat pbad
      let T := S.map ρ.toEquiv.toEmbedding
      let η : H0 ≃g expand P S := ⟨Equiv.refl _,fun {_ _} => by simp only [eq,Equiv.refl_apply]⟩
      let λ' : H0 ≃g expand R T := η.trans (expandIso ρ S)
      have lastMap : λ' (Fin.last k) = Fin.last k := by
        have ηlast : η (Fin.last k) = Fin.last k := rfl
        change (expandIso ρ S) (η (Fin.last k)) = _
        rw [ηlast]
        change (liftPerm ρ.toEquiv) (Fin.last k) = _
        simp [liftPerm]
      have mins (w) : rank (expand R T) (Fin.last k) ≤ rank (expand R T) w := by
        have h := min0 (λ'.symm w)
        rw [rank_iso λ' (Fin.last k),rank_iso λ' (λ'.symm w),lastMap] at h
        simpa using h
      have freeR : R.CliqueFree 3 := pfree.comap ⟨ρ.symm.toEmbedding.toCopy⟩
      rcases step k (by omega) R hR freeR (satIso ρ psat) T (dominates_map ρ S dom)
        (satIso λ' sat0) mins with found | ⟨Q,hQ,⟨θ⟩⟩
      · exact (avoid (isoFound σ (isoFound λ'.symm found))).elim
      · exact ⟨Q,hQ,⟨(σ.symm.trans λ').trans θ⟩⟩
  intro C ct _
  let family : Set (SimpleGraph (Fin 19)) := {D | D.CliqueFree 3}
  obtain ⟨P,sub,hm⟩ := family.toFinite.exists_le_maximal (show C ∈ family from ct)
  by_contra avoid
  have pbad : ¬Found P := fun found => avoid (pushFound (Function.Embedding.refl _)
    (fun _ _ h => sub h) found)
  obtain ⟨Q,member,_⟩ := classify 19 le_rfl P hm.1 (saturated_of_maximal hm) pbad
  have noRows : (rows 19).toList = [] := List.length_eq_zero_iff.mp (by simpa using terminal)
  simpa [noRows] using member

theorem registered_of_rows (rows : RowArray) (initial : (rows 0).size ≠ 0)
    (terminal : (rows 19).size = 0) (step : Step rows) :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1.H2 :=
  registered_of_maximal_rows rows initial terminal (fun k hk p hp _ _ => step k hk p hp)

/-- Bounds for the two preliminary degree rejections. -/
theorem rank_degree {k} (G : SimpleGraph (Fin k)) (bound : k ≤ 19) (a b : Fin k)
    (le : rank G a ≤ rank G b) : G.degree a ≤ G.degree b := by
  classical
  let W (v : Fin k) : ℤ := ∑ u, if G.Adj v u then (32 : ℤ)^(19-G.degree u) else 0
  have nonneg (v) : 0 ≤ W v := by
    apply Finset.sum_nonneg
    intro i _
    split_ifs <;> positivity
  have cap (v) : W v < (32 : ℤ)^20 := by
    calc
      W v ≤ ∑ _ : Fin k, (32 : ℤ)^19 := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs
        · exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
        · positivity
      _ = (k : ℤ) * (32 : ℤ)^19 := by simp
      _ ≤ 19 * (32 : ℤ)^19 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (by positivity)
      _ < (32 : ℤ)^20 := by norm_num
  change (G.degree a : ℤ) * (32 : ℤ)^20 - W a ≤ (G.degree b : ℤ) * (32 : ℤ)^20 - W b at le
  by_contra! rev
  have deg : (G.degree b : ℤ) + 1 ≤ G.degree a := by exact_mod_cast (Nat.succ_le_of_lt rev)
  have mul := mul_le_mul_of_nonneg_right deg (show (0 : ℤ) ≤ 32^20 by positivity)
  linarith only [le,mul,nonneg b,cap a]

private def castEmb (k : ℕ) : Fin k ↪ Fin (k+1) := ⟨Fin.castSucc,Fin.castSucc_injective k⟩

theorem last_degree {k} (P : SimpleGraph (Fin k)) (S : Finset (Fin k)) :
    (expand P S).degree (Fin.last k) = S.card := by
  classical
  have hood : (expand P S).neighborFinset (Fin.last k) = S.map (castEmb k) := by
    ext v
    induction v using Fin.lastCases with
    | last =>
      constructor
      · intro h
        have loop := ((expand P S).mem_neighborFinset _ _).mp h
        exact (loop.ne rfl).elim
      · intro h
        obtain ⟨i,_,eq⟩ := Finset.mem_map.mp h
        exact ((Fin.castSucc_lt_last i).ne eq).elim
    | cast i =>
      have mem : i.castSucc ∈ S.map (castEmb k) ↔ i ∈ S := Finset.mem_map' ..
      rw [(expand P S).mem_neighborFinset,last_old,mem]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,hood,Finset.card_map]

theorem old_degree_le {k} (P : SimpleGraph (Fin k)) (S : Finset (Fin k)) (i : Fin k) :
    (expand P S).degree i.castSucc ≤ P.degree i + 1 := by
  classical
  let T := (P.neighborFinset i).map (castEmb k)
  have sub : (expand P S).neighborFinset i.castSucc ⊆ insert (Fin.last k) T := by
    intro v
    induction v using Fin.lastCases with
    | last => exact fun _ => Finset.mem_insert_self _ _
    | cast j =>
      intro h
      have edge := ((old_old P S i j).mp (((expand P S).mem_neighborFinset _ _).mp h)).1
      exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem (castEmb k) ((P.mem_neighborFinset _ _).mpr edge))
  have sz : T.card = P.degree i := by simp [T]
  rw [← (expand P S).card_neighborFinset_eq_degree]
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans (by rw [sz]))

theorem size_guard {k} (P : SimpleGraph (Fin k)) (S : Finset (Fin k)) (bound : k < 19)
    (chosen : ∀ w, rank (expand P S) (Fin.last k) ≤ rank (expand P S) w) (i : Fin k) :
    S.card ≤ P.degree i + 1 := by
  rw [← last_degree P]
  exact (rank_degree _ (by omega) _ _ (chosen i.castSucc)).trans (old_degree_le P S i)

def neighborhood (k : ℕ) (s : Fin (2^k)) : Finset (Fin k) :=
  univ.filter fun i => s.val.testBit i.val = true

/-- BBHFinite.mask_of_set, restricted to the verifier's little-endian
mask. Every mathematical neighborhood is represented in the numeric loop. -/
theorem encode_set {k} (S : Finset (Fin k)) : ∃ s : Fin (2^k), neighborhood k s = S := by
  have bitset (U : Finset (Fin k)) : ∃ w < 2^k, ∀ x : Fin k, w.testBit x.val = true ↔ x ∈ U := by
    induction U using Finset.induction_on with
    | empty => exact ⟨0,Nat.two_pow_pos _,by simp⟩
    | @insert a U fresh ih =>
      obtain ⟨w,_,ew⟩ := ih
      refine ⟨(w ||| 2^a.val)%2^k,Nat.mod_lt _ (Nat.two_pow_pos _),fun x => ?_⟩
      simp only [Nat.testBit_mod_two_pow,decide_eq_true x.isLt,Bool.true_and,
        Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,
        Finset.mem_insert,ew x,Fin.ext_iff]
      aesop
  obtain ⟨w,hw,h⟩ := bitset S
  refine ⟨⟨w,hw⟩,?_⟩
  ext i
  simpa [neighborhood] using h i

def MaskStep (rows : RowArray) : Prop :=
  ∀ k, k < 19 → ∀ idx : Fin (rows k).size, ∀ s : Fin (2^k),
    let P := (rows k)[idx.val]
    let S := neighborhood k s
    P.CliqueFree 3 → Saturated P → Dominates P S → Saturated (expand P S) →
    (∀ w, rank (expand P S) (Fin.last k) ≤ rank (expand P S) w) →
    Found (expand P S) ∨ ∃ Q ∈ (rows (k+1)).toList, Nonempty (expand P S ≃g Q)

/-- Numeric-index version of the bridge. -/
theorem registered_of_mask_rows (rows : RowArray) (initial : (rows 0).size ≠ 0)
    (terminal : (rows 19).size = 0) (step : MaskStep rows) :
    OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1.H2 := by
  apply registered_of_maximal_rows rows initial terminal
  intro k hk P hp free sat S
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hp
  have ismall : i < (rows k).size := by simpa using hi
  have ieq : (rows k)[i] = P := by simpa using eq
  obtain ⟨s,seq⟩ := encode_set S
  have h := step k hk ⟨i,ismall⟩ s
  simpa only [ieq,seq] using h (ieq.symm ▸ free) (ieq.symm ▸ sat)

end OrderTen.Canonical

/-! Append this section after OrderTen.Canonical and OrderTen.MaximalRow in
the single registered proof file. The first two imports above are shared.
The bit-sliced neighborhood coverage adapts the doubling truth table in
@KoaOkano's checked order-seven/eight certificate. -/

namespace OrderTen.Packed

open SimpleGraph Finset

/-- A bit of this word represents an entire neighborhood of the new vertex.
`on` and `off` constrain individual old vertices. -/
def cube (on off : ℕ → Bool) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let half := 2^k
    let inner := cube on off k % 2^half
    (if on k then 0 else inner) ||| (if off k then 0 else inner <<< half)

def Fits (on off : ℕ → Bool) (k s : ℕ) : Prop :=
  ∀ i < k, (on i = true → s.testBit i = true) ∧ (off i = true → s.testBit i = false)

private theorem fits_succ (on off : ℕ → Bool) (k s : ℕ) :
    Fits on off (k+1) s ↔ Fits on off k s ∧
      (on k = true → s.testBit k = true) ∧ (off k = true → s.testBit k = false) := by
  constructor
  · exact fun h => ⟨fun i hi => h i (by omega),h k (by omega)⟩
  · rintro ⟨h,last⟩ i hi
    by_cases eq : i = k
    · simpa only [eq] using last
    · exact h i (by omega)

theorem cube_iff (on off : ℕ → Bool) (k s : ℕ) (small : s < 2^k) :
    (cube on off k).testBit s = true ↔ Fits on off k s := by
  induction k generalizing s with
  | zero =>
    have hs : s = 0 := by simpa using small
    simp [hs,cube,Fits]
  | succ k ih =>
    rw [fits_succ]
    by_cases low : s < 2^k
    · have top := Nat.testBit_lt_two_pow low
      cases onk : on k <;> cases offk : off k <;>
        simp [cube,onk,offk,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
          low,Nat.not_le_of_gt low,top,ih s low]
    · let t := s - 2^k
      have lt : t < 2^k := by dsimp [t]; rw [pow_succ] at small; omega
      have ge := Nat.le_of_not_lt low
      have top := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ge small
      have before (i : ℕ) (hi : i < k) : s.testBit i = t.testBit i := by
        conv_lhs => rw [show s = 2^k*1+t by dsimp [t]; omega]
        rw [Nat.testBit_two_pow_mul_add _ lt,if_pos hi]
      have same : Fits on off k s ↔ Fits on off k t := by
        constructor <;> intro h i hi <;> simpa only [before i hi] using h i hi
      have inner : (cube on off k).testBit (s-2^k) = true ↔ Fits on off k t := ih t lt
      cases onk : on k <;> cases offk : off k <;>
        simp [cube,onk,offk,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
          low,ge,show s-2^k < 2^k from lt,top,same,inner]

def unionWords {α : Type*} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | x :: xs => f x ||| unionWords f xs

private theorem unionWords_iff {α : Type*} (f : α → ℕ) (xs : List α) (s : ℕ) :
    (unionWords f xs).testBit s = true ↔ ∃ x ∈ xs, (f x).testBit s = true := by
  induction xs with
  | nil => simp [unionWords]
  | cons a as ih => simp [unionWords,Nat.testBit_or,ih]

private def atVertex {k} (p : Fin k → Bool) (i : ℕ) : Bool :=
  if h : i < k then p ⟨i,h⟩ else false

@[simp] private theorem at_fin {k} (p : Fin k → Bool) (i : Fin k) :
    atVertex p i.val = p i := by simp [atVertex,i.isLt]

private def omitted {k} (adj : Fin k → Fin k → Bool) (v : Fin k) : ℕ :=
  cube (atVertex (fun _ : Fin k => false))
    (atVertex fun i => decide (i=v) || adj v i) k

private def blocked {k} (adj : Fin k → Fin k → Bool) (u v : Fin k) : ℕ :=
  if u=v ∨ adj u v = true then 0 else
    cube (atVertex fun i => decide (i=u) || (adj u i && adj v i))
      (atVertex fun i => decide (i=v)) k

def survivorWord (k : ℕ) (adj : Fin k → Fin k → Bool) : ℕ :=
  let vs := List.finRange k
  let bad := unionWords (omitted adj) vs |||
    unionWords (fun u => unionWords (blocked adj u) vs) vs
  (2^(2^k)-1) ^^^ bad

/-- Split a truth table at its midpoint, skipping empty subtrees. Visiting
the low half first keeps the witnesses in increasing neighborhood order. -/
def bits : ℕ → ℕ → List ℕ
  | 0,w => if w.testBit 0 then [0] else []
  | k+1,w =>
    if w=0 then [] else
    let half := 2^k
    bits k (w % 2^half) ++ (bits k (w >>> half)).map (fun i => half+i)

theorem mem_bits (k w s : ℕ) : s ∈ bits k w ↔ s < 2^k ∧ w.testBit s = true := by
  induction k generalizing w s with
  | zero =>
    by_cases z : s = 0
    · subst s; cases h : w.testBit 0 <;> simp [bits,h]
    · have nz : ¬s<1 := by omega
      cases h : w.testBit 0 <;> simp [bits,h,z,nz]
  | succ k ih =>
    by_cases wz : w = 0
    · simp [bits,wz]
    rw [bits,if_neg wz,List.mem_append,List.mem_map,ih]
    constructor
    · rintro (⟨lo,hit⟩ | ⟨t,ht,rfl⟩)
      · exact ⟨by rw [pow_succ]; omega,by simpa [Nat.testBit_mod_two_pow,lo] using hit⟩
      · obtain ⟨lt,hit⟩ := (ih _ _).mp ht
        exact ⟨by rw [pow_succ]; omega,by simpa [Nat.testBit_shiftRight,Nat.add_comm] using hit⟩
    · rintro ⟨hs,hit⟩
      by_cases lo : s < 2^k
      · exact Or.inl ⟨lo,by simpa [Nat.testBit_mod_two_pow,lo] using hit⟩
      · let t := s - 2^k
        have lt : t < 2^k := by dsimp [t]; rw [pow_succ] at hs; omega
        have eq : 2^k+t=s := by dsimp [t]; omega
        have shifted : (w >>> 2^k).testBit t = w.testBit s := by
          rw [Nat.testBit_shiftRight]; congr 1 <;> omega
        exact Or.inr ⟨t,(ih _ _).mpr ⟨lt,shifted.trans hit⟩,eq⟩

theorem bits_increasing (k w : ℕ) : (bits k w).Pairwise (· < ·) := by
  induction k generalizing w with
  | zero => cases h : w.testBit 0 <;> simp [bits,h]
  | succ k ih =>
    by_cases wz : w = 0
    · simp [bits,wz]
    rw [bits,if_neg wz,List.pairwise_append]
    refine ⟨ih _,List.pairwise_map.mpr ((ih _).imp fun h => Nat.add_lt_add_left h _),?_⟩
    intro x hx y hy
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
    have := ((mem_bits _ _ _).mp hx).1
    omega

def rawCandidates (k : ℕ) (adj : Fin k → Fin k → Bool) : List ℕ :=
  bits k (survivorWord k adj)

def candidates {k} (P : SimpleGraph (Fin k)) [DecidableRel P.Adj] : List ℕ :=
  rawCandidates k (fun u v => decide (P.Adj u v))

private theorem fits_fin {k} (p q : Fin k → Bool) (s : Fin (2^k)) :
    Fits (atVertex p) (atVertex q) k s.val ↔
      ∀ i : Fin k, (p i = true → i ∈ Canonical.neighborhood k s) ∧
        (q i = true → i ∉ Canonical.neighborhood k s) := by
  constructor
  · intro h i
    have t := h i.val i.isLt
    cases b : s.val.testBit i.val <;> simpa [atVertex,i.isLt,Canonical.neighborhood,b] using t
  · intro h i hi
    have t := h ⟨i,hi⟩
    cases b : s.val.testBit i <;> simpa [atVertex,hi,Canonical.neighborhood,b] using t

private theorem omitted_iff {k} (P : SimpleGraph (Fin k)) [DecidableRel P.Adj]
    (s : Fin (2^k)) (v : Fin k) :
    (omitted (fun x y => decide (P.Adj x y)) v).testBit s.val = true ↔
      v ∉ Canonical.neighborhood k s ∧ ∀ u ∈ Canonical.neighborhood k s, ¬P.Adj u v := by
  rw [omitted,cube_iff _ _ _ _ s.isLt,fits_fin]
  constructor
  · intro h
    exact ⟨(h v).2 (by simp),fun u um uv => (h u).2 (by simp [uv.symm]) um⟩
  · rintro ⟨out,no⟩ i
    refine ⟨by simp,?_⟩
    intro req im
    rcases Bool.or_eq_true_iff.mp req with eq | adj
    · exact out ((of_decide_eq_true eq : i = v) ▸ im)
    · exact no i im (of_decide_eq_true adj).symm

private theorem blocked_iff {k} (P : SimpleGraph (Fin k)) [DecidableRel P.Adj]
    (s : Fin (2^k)) (u v : Fin k) :
    (blocked (fun x y => decide (P.Adj x y)) u v).testBit s.val = true ↔
      u ≠ v ∧ ¬P.Adj u v ∧ u ∈ Canonical.neighborhood k s ∧ v ∉ Canonical.neighborhood k s ∧
        ∀ w, P.Adj u w → P.Adj v w → w ∈ Canonical.neighborhood k s := by
  by_cases uv : u = v
  · simp [blocked,uv]
  by_cases edge : P.Adj u v
  · simp [blocked,edge]
  rw [blocked,if_neg (by simpa using (not_or.mpr ⟨uv,edge⟩ : ¬(u=v ∨ P.Adj u v))),
    cube_iff _ _ _ _ s.isLt,fits_fin]
  constructor
  · intro h
    exact ⟨uv,edge,(h u).1 (by simp),(h v).2 (by simp),
      fun w uw vw => (h w).1 (by simp [uw,vw])⟩
  · rintro ⟨_,_,inside,outside,all⟩ i
    constructor
    · intro req
      rcases Bool.or_eq_true_iff.mp req with eq | both
      · simpa only [of_decide_eq_true eq] using inside
      · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
        exact all i (of_decide_eq_true a) (of_decide_eq_true b)
    · exact fun eq => (of_decide_eq_true eq : i=v).symm ▸ outside

def PairCondition {k} (P : SimpleGraph (Fin k)) (S : Finset (Fin k)) : Prop :=
  ∀ u v, u ≠ v → ¬P.Adj u v → u ∈ S → v ∉ S → ∃ w, P.Adj u w ∧ P.Adj v w ∧ w ∉ S

private theorem word_iff {k} (P : SimpleGraph (Fin k)) [DecidableRel P.Adj] (s : Fin (2^k)) :
    (survivorWord k (fun u v => decide (P.Adj u v))).testBit s.val = true ↔
      Canonical.Dominates P (Canonical.neighborhood k s) ∧ PairCondition P (Canonical.neighborhood k s) := by
  classical
  have not_bad (w : ℕ) : ((2^(2^k)-1) ^^^ w).testBit s.val = true ↔ ¬w.testBit s.val = true := by
    have top : (2^(2^k)-1 : ℕ).testBit s.val = true := by simp [s.isLt]
    rw [Nat.testBit_xor,top]
    cases w.testBit s.val <;> decide
  unfold survivorWord
  simp only [not_bad,Nat.testBit_or,Bool.or_eq_true,unionWords_iff,List.mem_finRange,
    true_and,omitted_iff,blocked_iff]
  unfold Canonical.Dominates PairCondition
  constructor
  · intro h
    constructor
    · intro v out
      by_contra! fail
      exact h (Or.inl ⟨v,out,fail⟩)
    · intro u v ne miss inside outside
      by_contra fail
      exact h (Or.inr ⟨u,v,ne,miss,inside,outside,fun w uw vw => by
        by_contra absent; exact fail ⟨w,uw,vw,absent⟩⟩)
  · rintro ⟨dom,pair⟩ (⟨v,out,no⟩ | ⟨u,v,ne,miss,inside,outside,all⟩)
    · obtain ⟨x,xs,xv⟩ := dom v out
      exact no x xs xv
    · obtain ⟨w,uw,vw,absent⟩ := pair u v ne miss inside outside
      exact absent (all w uw vw)

private theorem saturation_iff {k} (P : SimpleGraph (Fin k)) (S : Finset (Fin k))
    (satP : Canonical.Saturated P) : Canonical.Saturated (Canonical.expand P S) ↔
      Canonical.Dominates P S ∧ PairCondition P S := by
  classical
  let E := Canonical.expand P S
  have root (i : Fin k) : E.Adj i.castSucc (Fin.last k) ↔ i ∈ S := by
    rw [E.adj_comm,Canonical.last_old]
  constructor
  · intro sat
    constructor
    · intro v out
      obtain ⟨z,rz,vz⟩ := sat (Fin.last k) v.castSucc (Fin.castSucc_lt_last v).ne'
        (fun e => out ((Canonical.last_old _ _ _).mp e))
      revert rz vz
      refine Fin.lastCases ?_ (fun w a b => ?_) z
      · exact fun loop => (loop.ne rfl).elim
      · exact ⟨w,(Canonical.last_old _ _ _).mp a,((Canonical.old_old _ _ _ _).mp b).1.symm⟩
    · intro u v ne miss inside outside
      obtain ⟨z,uz,vz⟩ := sat u.castSucc v.castSucc ((Fin.castSucc_injective _).ne ne)
        (fun e => miss ((Canonical.old_old _ _ _ _).mp e).1)
      revert uz vz
      refine Fin.lastCases ?_ (fun w a b => ?_) z
      · exact fun _ h => (outside ((root v).mp h)).elim
      · obtain ⟨uw,guard⟩ := (Canonical.old_old _ _ _ _).mp a
        exact ⟨w,uw,((Canonical.old_old _ _ _ _).mp b).1,fun ws => guard ⟨inside,ws⟩⟩
  · rintro ⟨dom,pair⟩
    have mixed (u v : Fin k) (ne : u ≠ v) (hu : u ∈ S) (hv : v ∉ S)
        (miss : ¬ E.Adj u.castSucc v.castSucc) :
        ∃ z, E.Adj u.castSucc z ∧ E.Adj v.castSucc z := by
      have no : ¬P.Adj u v := fun e => miss ((Canonical.old_old _ _ _ _).mpr ⟨e,fun h => hv h.2⟩)
      obtain ⟨w,uw,vw,wo⟩ := pair u v ne no hu hv
      exact ⟨w.castSucc,(Canonical.old_old _ _ _ _).mpr ⟨uw,fun h => wo h.2⟩,
        (Canonical.old_old _ _ _ _).mpr ⟨vw,fun h => wo h.2⟩⟩
    have rootPair (v : Fin k) (miss : ¬ E.Adj (Fin.last k) v.castSucc) :
        ∃ z, E.Adj (Fin.last k) z ∧ E.Adj v.castSucc z := by
      have out : v ∉ S := fun h => miss ((Canonical.last_old _ _ _).mpr h)
      obtain ⟨w,ws,wv⟩ := dom v out
      exact ⟨w.castSucc,(Canonical.last_old _ _ _).mpr ws,
        (Canonical.old_old _ _ _ _).mpr ⟨wv.symm,fun h => out h.1⟩⟩
    intro x y
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => exact fun ne => (ne rfl).elim
      | cast v => exact fun _ => rootPair v
    | cast u =>
      induction y using Fin.lastCases with
      | last =>
        intro _ no
        obtain ⟨z,h,k⟩ := rootPair u (fun h => no h.symm)
        exact ⟨z,k,h⟩
      | cast v =>
        intro hne miss
        have ne : u ≠ v := fun eq => hne (congrArg Fin.castSucc eq)
        by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
        · exact ⟨Fin.last k,(root u).mpr hu,(root v).mpr hv⟩
        · exact mixed u v ne hu hv miss
        · obtain ⟨z,h,k'⟩ := mixed v u ne.symm hv hu (fun h => miss h.symm)
          exact ⟨z,k',h⟩
        · have no : ¬P.Adj u v := fun e => miss ((Canonical.old_old _ _ _ _).mpr ⟨e,fun h => hu h.1⟩)
          obtain ⟨w,uw,vw⟩ := satP u v ne no
          exact ⟨w.castSucc,(Canonical.old_old _ _ _ _).mpr ⟨uw,fun h => hu h.1⟩,
            (Canonical.old_old _ _ _ _).mpr ⟨vw,fun h => hv h.1⟩⟩

theorem mem_candidates_iff {k} (P : SimpleGraph (Fin k)) [DecidableRel P.Adj]
    (satP : Canonical.Saturated P) (s : Fin (2^k)) :
    s.val ∈ candidates P ↔ Canonical.Dominates P (Canonical.neighborhood k s) ∧
      Canonical.Saturated (Canonical.expand P (Canonical.neighborhood k s)) := by
  rw [candidates,rawCandidates,mem_bits,word_iff,saturation_iff _ _ satP]
  have := s.isLt
  tauto

def childAdj (k : ℕ) (adj : Fin k → Fin k → Bool) (s : ℕ) :
    Fin (k+1) → Fin (k+1) → Bool :=
  Fin.lastCases (Fin.lastCases false (fun j => s.testBit j.val))
    (fun i => Fin.lastCases (s.testBit i.val)
      (fun j => adj i j && !(s.testBit i.val && s.testBit j.val)))

private theorem child_correct {k} (P : SimpleGraph (Fin k)) [DecidableRel P.Adj] (s : Fin (2^k)) :
    ∀ i j, childAdj k (fun u v => decide (P.Adj u v)) s.val i j = true ↔
      (Canonical.expand P (Canonical.neighborhood k s)).Adj i j := by
  intro i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases <;>
      simp [childAdj,Canonical.neighborhood]
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [(Canonical.expand _ _).adj_comm]
      simp [childAdj,Canonical.neighborhood]
    | cast j =>
      cases hi : s.val.testBit i.val <;> cases hj : s.val.testBit j.val <;>
        simp [childAdj,Canonical.neighborhood,hi,hj]

def degreeB {n} (adj : Fin n → Fin n → Bool) (i : Fin n) : ℕ :=
  ((univ : Finset (Fin n)).filter fun j => adj i j = true).card

def scoreB {n} (adj : Fin n → Fin n → Bool) (deg : Fin n → ℕ) (v : Fin n) : ℤ :=
  (deg v : ℤ) * (32 : ℤ)^20 - ∑ u, if adj v u then (32 : ℤ)^(19-deg u) else 0

open scoped Classical in
private theorem degreeB_eq {n} (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (spec : ∀ i j, adj i j = true ↔ G.Adj i j) (i : Fin n) : degreeB adj i = G.degree i := by
  classical
  rw [degreeB,← G.card_neighborFinset_eq_degree]
  congr 1
  ext j
  simp [spec,G.mem_neighborFinset]

open scoped Classical in
private theorem scoreB_eq {n} (G : SimpleGraph (Fin n)) (adj : Fin n → Fin n → Bool)
    (deg : Fin n → ℕ) (ds : ∀ i, deg i = G.degree i)
    (spec : ∀ i j, adj i j = true ↔ G.Adj i j) (v : Fin n) : scoreB adj deg v = Canonical.rank G v := by
  classical
  unfold scoreB Canonical.rank
  simp only [ds,spec]

/-- Precompute all degrees once. Only a vertex with degree equal to the
root degree needs another histogram for the tie break. -/
def rootBest {k} (adj : Fin (k+1) → Fin (k+1) → Bool) : Bool :=
  let degrees := Array.ofFn (degreeB adj)
  let deg (i : Fin (k+1)) : ℕ := (degrees[i.val]?).getD 0
  let r := Fin.last k
  let d := deg r
  let key := scoreB adj deg r
  (List.finRange k).all fun i =>
    decide (d < deg i.castSucc) ||
      (decide (d = deg i.castSucc) && decide (key ≤ scoreB adj deg i.castSucc))

theorem rootBest_iff {k} (bound : k < 19) (G : SimpleGraph (Fin (k+1)))
    (adj : Fin (k+1) → Fin (k+1) → Bool) (spec : ∀ i j, adj i j = true ↔ G.Adj i j) :
    rootBest adj = true ↔ ∀ v, Canonical.rank G (Fin.last k) ≤ Canonical.rank G v := by
  classical
  let ds (i : Fin (k+1)) : ℕ := ((Array.ofFn (degreeB adj))[i.val]?).getD 0
  have vals (i : Fin (k+1)) : ds i = G.degree i := by
    simpa [ds,Array.getElem?_ofFn,i.isLt] using degreeB_eq G adj spec i
  have score := scoreB_eq G adj ds vals spec
  have test : rootBest adj = true ↔ ∀ i : Fin k,
      G.degree (Fin.last k) < G.degree i.castSucc ∨
      G.degree (Fin.last k) = G.degree i.castSucc ∧
        Canonical.rank G (Fin.last k) ≤ Canonical.rank G i.castSucc := by
    change (List.finRange k).all (fun i =>
      decide (ds (Fin.last k) < ds i.castSucc) ||
      (decide (ds (Fin.last k) = ds i.castSucc) &&
        decide (scoreB adj ds (Fin.last k) ≤ scoreB adj ds i.castSucc))) = true ↔ _
    simp only [List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,score,vals]
  rw [test]
  constructor
  · intro all v
    induction v using Fin.lastCases with
    | last => exact le_rfl
    | cast i =>
      rcases all i with smaller | ⟨_,le⟩
      · by_contra! rev
        exact (Nat.not_le_of_lt smaller) (Canonical.rank_degree G (by omega) _ _ rev.le)
      · exact le
  · intro all i
    have h := all i.castSucc
    rcases lt_or_eq_of_le (Canonical.rank_degree G (by omega) _ _ h) with lt | eq
    · exact Or.inl lt
    · exact Or.inr ⟨eq,h⟩

def ones (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => ones s k + (if s.testBit k then 1 else 0)

private theorem ones_congr (k s t : ℕ) (eq : ∀ i < k, s.testBit i = t.testBit i) :
    ones s k = ones t k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ones,ones,ih (fun i hi => eq i (by omega)),eq k (by omega)]

private theorem ones_sum (s k : ℕ) : ones s k = ∑ i : Fin k, if s.testBit i.val then 1 else 0 := by
  induction k with
  | zero => simp [ones]
  | succ k ih => simp only [ones,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,ih]

private theorem ones_card {k} (s : Fin (2^k)) : ones s.val k = (Canonical.neighborhood k s).card := by
  rw [ones_sum,Canonical.neighborhood,Finset.card_filter]

private def readBand (a : Array ℕ) (i : ℕ) := a[i]?.getD 0

private def joinWords (half low high : ℕ) :=
  (low % 2^half) ||| ((high % 2^half) <<< half)

private theorem join_low (half low high i : ℕ) (h : i < half) :
    (joinWords half low high).testBit i = low.testBit i := by
  simp [joinWords,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,h,Nat.not_le_of_gt h]

private theorem join_high (half low high i : ℕ) (h : half ≤ i) (len : i-half < half) :
    (joinWords half low high).testBit i = high.testBit (i-half) := by
  simp [joinWords,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,h,len,Nat.not_lt_of_ge h]

/-- Entry `d` of the table is the truth word of neighborhoods of size at
most `d`. All entries for a layer share the previous layer. -/
def sizeBands (cap : ℕ) : ℕ → Array ℕ
  | 0 => Array.replicate (cap+1) 1
  | k+1 =>
    let a := sizeBands cap k
    Array.ofFn fun d : Fin (cap+1) =>
      joinWords (2^k) (readBand a d.val) (if d.val=0 then 0 else readBand a (d.val-1))

private theorem band_succ (cap k d : ℕ) (dc : d ≤ cap) :
    readBand (sizeBands cap (k+1)) d =
      joinWords (2^k) (readBand (sizeBands cap k) d)
        (if d=0 then 0 else readBand (sizeBands cap k) (d-1)) := by
  have hd : d < cap+1 := by omega
  simp [sizeBands,readBand,hd,Array.getElem?_ofFn]

theorem band_iff (cap k d s : ℕ) (dc : d ≤ cap) (small : s < 2^k) :
    (readBand (sizeBands cap k) d).testBit s = true ↔ ones s k ≤ d := by
  induction k generalizing s d with
  | zero =>
    have hs : s=0 := by simpa using small
    have hd : d < cap+1 := by omega
    simp [hs,ones,sizeBands,readBand,hd,Array.getElem?_replicate]
  | succ k ih =>
    rw [band_succ _ _ _ dc,ones]
    by_cases low : s < 2^k
    · rw [join_low _ _ _ _ low,Nat.testBit_lt_two_pow low,ih d s dc low]
      simp
    · let t := s - 2^k
      have ge := Nat.le_of_not_lt low
      have lt : t < 2^k := by dsimp [t]; rw [pow_succ] at small; omega
      have top := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ge small
      have old : ones s k = ones t k := by
        apply ones_congr
        intro i hi
        conv_lhs => rw [show s=2^k*1+t by dsimp [t]; omega]
        rw [Nat.testBit_two_pow_mul_add _ lt,if_pos hi]
      rw [join_high _ _ _ _ ge lt,top,old]
      by_cases dz : d=0
      · simp [dz]
      · simp only [if_neg dz,if_true]
        rw [ih (d-1) t (by omega) lt]
        omega

def degreeCap {k} (adj : Fin k → Fin k → Bool) : ℕ :=
  (List.finRange k).foldr (fun i a => min (degreeB adj i+1) a) k

private theorem cap_bound {k} (P : SimpleGraph (Fin k)) [DecidableRel P.Adj] (bound : k < 19)
    (s : Fin (2^k)) (minim : ∀ w, Canonical.rank (Canonical.expand P (Canonical.neighborhood k s)) (Fin.last k)
      ≤ Canonical.rank (Canonical.expand P (Canonical.neighborhood k s)) w) :
    ones s.val k ≤ degreeCap (fun i j => decide (P.Adj i j)) := by
  rw [ones_card]
  let S := Canonical.neighborhood k s
  let adj (i j : Fin k) := decide (P.Adj i j)
  have d (i : Fin k) : degreeB adj i = P.degree i := degreeB_eq P adj (fun _ _ => by simp [adj]) i
  have all (l : List (Fin k)) : S.card ≤ l.foldr (fun i a => min (degreeB adj i+1) a) k := by
    induction l with
    | nil => simpa using card_le_univ S
    | cons i l ih =>
      apply le_min _ ih
      rw [d]
      exact Canonical.size_guard P S bound minim i
  exact all (List.finRange k)

def rawCanonicalCandidates (k : ℕ) (adj : Fin k → Fin k → Bool) : List ℕ :=
  let cap := degreeCap adj
  let word := survivorWord k adj &&& readBand (sizeBands cap k) cap
  (bits k word).filter fun s => rootBest (childAdj k adj s)

def canonicalCandidates {k} (P : SimpleGraph (Fin k)) [DecidableRel P.Adj] : List ℕ :=
  rawCanonicalCandidates k (fun u v => decide (P.Adj u v))

theorem mem_canonical_iff {k} (P : SimpleGraph (Fin k)) [DecidableRel P.Adj] (bound : k < 19)
    (satP : Canonical.Saturated P) (s : Fin (2^k)) :
    s.val ∈ canonicalCandidates P ↔
      (Canonical.Dominates P (Canonical.neighborhood k s) ∧
        Canonical.Saturated (Canonical.expand P (Canonical.neighborhood k s))) ∧
      ∀ w, Canonical.rank (Canonical.expand P (Canonical.neighborhood k s)) (Fin.last k) ≤
        Canonical.rank (Canonical.expand P (Canonical.neighborhood k s)) w := by
  let adj (u v : Fin k) := decide (P.Adj u v)
  have sem : (survivorWord k adj).testBit s.val = true ↔ Canonical.Dominates P (Canonical.neighborhood k s) ∧
      Canonical.Saturated (Canonical.expand P (Canonical.neighborhood k s)) := by
    simpa only [candidates,rawCandidates,mem_bits,s.isLt,true_and,adj] using mem_candidates_iff P satP s
  change s.val ∈ (bits k (survivorWord k adj &&& readBand (sizeBands (degreeCap adj) k) (degreeCap adj))).filter _ ↔ _
  rw [List.mem_filter,mem_bits,Nat.testBit_and,Bool.and_eq_true,sem,
    band_iff _ _ _ _ le_rfl s.isLt,rootBest_iff bound _ _ (child_correct P s)]
  constructor
  · rintro ⟨⟨_,both,_⟩,least⟩
    exact ⟨both,least⟩
  · rintro ⟨both,least⟩
    exact ⟨⟨s.isLt,both,cap_bound P bound s least⟩,least⟩

end OrderTen.Packed

namespace OrderTen.Decode

abbrev Rows := Array Nat

def row (g : Rows) (i : Nat) : Nat := g[i]?.getD 0

def mask (n : Nat) := 2^n-1

def vertices (n bits : Nat) : List Nat :=
  (List.range n).filter fun i => bits.testBit i

def card (v : Nat) : Nat :=
  let a := v - ((v >>> 1) &&& 0x55555555)
  let b := (a &&& 0x33333333) + ((a >>> 2) &&& 0x33333333)
  let c := (b + (b >>> 4)) &&& 0x0f0f0f0f
  let d := c + (c >>> 8)
  (d + (d >>> 16)) &&& 0x3f

def extend (g : Rows) (s : Nat) : Rows :=
  let k := g.size
  (Array.ofFn fun i : Fin k =>
    if s.testBit i then ((row g i &&& (mask k ^^^ s)) ||| (1 <<< k)) else row g i).push s

def edge (g : Rows) (i j : Nat) := (row g i).testBit j

def hole : Array Nat := #[54,13,139,54,9,73,32,4,512,256]

def readBits (word start width : Nat) := (word >>> start) &&& mask width

def width (count : Nat) := if count ≤ 1 then 0 else (count-1).log2+1

/-- Each little-endian field describes an old row and the new vertex's
neighborhood. The new vertex receives the last index. -/
def buildLayer (prior : Array Rows) (k count seeds : Nat) : Array Rows :=
  let w := width prior.size
  Array.ofFn fun i : Fin count =>
    let off := i.val*(w+k)
    let p := readBits seeds off w
    extend (prior[p]?.getD #[]) (readBits seeds (off+w) k)

def chooseUnrank (n r : Nat) : Nat := Id.run do
  let mut left := 10
  let mut rank := r
  let mut acc := 0
  for i in (List.range n).reverse do
    if left>0 && i.choose left ≤ rank then
      rank := rank-i.choose left
      left := left-1
      acc := acc ||| (1 <<< i)
  return acc

structure Cube where
  onBits : Nat
  offBits : Nat
  picked : Nat
  image : Array Nat
deriving Inhabited

def cubeOf (p : Rows) (picked : Nat) (f : Array Nat) : Cube := Id.run do
  let mut onBits := 0
  let mut offBits := 0
  for j in List.range 10 do
    for i in List.range j do
      if !(edge hole i j) then
        let x := row f i
        let y := row f j
        if x == p.size then offBits := offBits ||| (1 <<< y)
        else if y == p.size then offBits := offBits ||| (1 <<< x)
        else if edge p x y then onBits := onBits ||| (1 <<< x) ||| (1 <<< y)
  return ⟨onBits,offBits,picked,f⟩

def hit (s : Nat) (c : Cube) : Bool :=
  s &&& c.onBits == c.onBits && s &&& c.offBits == 0

def minimumChoice (n left used : Nat) (dom : Rows) : Nat × Nat := Id.run do
  let mut best := n
  let mut candidates := 0
  let mut count := n+11
  for i in vertices n left do
    let options := row dom i &&& (mask 10 ^^^ used)
    if card options < count then
      best := i
      candidates := options
      count := card options
  return (best,candidates)

/-- Search assigns old host vertices to hole-graph slots. Every recursive
call consumes a unit of the shared DFS budget, including success leaves. -/
def assign (g : Rows) : Nat → Nat → Nat → Nat → Rows → Array Nat →
    Nat × Option (Array Nat)
  | 0, budget, _, _, _, _ => (budget,none)
  | depth+1, budget, left, used, dom, img => Id.run do
    if budget==0 then return (0,none)
    let mut remaining := budget-1
    if left==0 then return (remaining,some img)
    let (v,opts) := minimumChoice g.size left used dom
    let tail := left ^^^ (1 <<< v)
    for t in vertices 10 opts do
      if remaining==0 then return (0,none)
      let next := (vertices g.size (row g v &&& tail)).foldl
        (fun a i => a.setIfInBounds i (row a i &&& row hole t)) dom
      let (fuel,result) := assign g depth remaining tail (used ||| (1 <<< t))
        next (img.setIfInBounds t v)
      remaining := fuel
      if result.isSome then return (remaining,result)
    return (remaining,none)

def findSubset (g : Rows) (set fuel : Nat) : Option (Array Nat) := Id.run do
  if card set != 10 then return none
  let chosen := vertices g.size set
  let deg := fun v => card (row g v &&& set)
  if chosen.any (fun v => deg v > 4) || (chosen.map deg).sum > 22 then return none
  let leaves := chosen.filter (fun i => deg i == 1)
  unless (chosen.filter (fun i => deg i == 0)).length ≥ 2 ||
      leaves.any (fun i => leaves.any (edge g i)) do return none
  let degreeDomains : Array Nat := #[1023,1023,63,47,13]
  let dom := Array.ofFn fun i : Fin g.size => row degreeDomains (deg i)
  return (assign g 11 fuel set 0 dom (Array.replicate 10 0)).2

def greedy (g : Rows) (reverse : Bool) : Nat := Id.run do
  let mut subset := mask g.size
  for _ in List.range (g.size-10) do
    let mut best := 0
    let mut degree := 0
    let mut selected := false
    for i in vertices g.size subset do
      let d := card (row g i &&& subset)
      if !selected || degree<d || (reverse && d==degree) then
        selected := true
        best := i
        degree := d
    subset := subset ^^^ (1 <<< best)
  return subset

inductive Move where
  | embed (image : Array Nat)
  | transfer
  | failure
deriving Inhabited

structure Cursor where
  bit : Nat
  recent : List Cube
deriving Inhabited

/-- The search and cache only suggest moves. A certificate checker must
separately verify every proposed injection or graph isomorphism. -/
def move (p : Rows) (s stream : Nat) (cursor : Cursor) : Move × Cursor := Id.run do
  let g := extend p s
  let n := g.size
  if n≥10 then
    let cached := cursor.recent.findIdx (hit s)
    if h : cached < cursor.recent.length then
      let c := cursor.recent[cached]
      return (.embed c.image,⟨cursor.bit,c :: cursor.recent.eraseIdx cached⟩)
    for t in (cursor.recent.take 3).map Cube.picked do
      if let some f := findSubset g t 64 then
        let c := cubeOf p t f
        return (.embed f,⟨cursor.bit,(c::cursor.recent).take 16⟩)
    for reverse in [false,true] do
      let t := greedy g reverse
      if let some f := findSubset g t 64 then
        let c := cubeOf p t f
        return (.embed f,⟨cursor.bit,(c::cursor.recent).take 16⟩)
  if !stream.testBit cursor.bit then
    return (.transfer,⟨cursor.bit+1,cursor.recent⟩)
  let w := width (n.choose 10)
  let t := chooseUnrank n (readBits stream (cursor.bit+1) w)
  match findSubset g t 10000000 with
  | none => return (.failure,cursor)
  | some f =>
    let c := cubeOf p t f
    return (.embed f,⟨cursor.bit+1+w,(c::cursor.recent).take 16⟩)

end OrderTen.Decode

namespace OrderTen.Decode

/-- The sorted multiset of neighbor colors is encoded in five-bit fields.
At every order in the table the fields cannot carry. These colors only
prune a search for a proposed permutation. -/
def signatures (g colors : Rows) : List Nat :=
  (List.range g.size).map fun i =>
    let counts := (vertices g.size (row g i)).foldl
      (fun h j => h + (1 <<< (5 * row colors j))) 0
    (row colors i <<< (5*g.size)) + counts

def colorPair (a b ca cb : Rows) : Rows × Rows × Bool :=
  let sa := signatures a ca
  let sb := signatures b cb
  let sorted := sa.mergeSort
  let classes := sorted.eraseDups
  ((sa.map classes.idxOf).toArray,(sb.map classes.idxOf).toArray,sorted == sb.mergeSort)

def refine (a b : Rows) : Nat → Rows → Rows → Option (Rows × Rows)
  | 0,ca,cb => some (ca,cb)
  | fuel+1,ca,cb =>
    let (xa,xb,matchHist) := colorPair a b ca cb
    if !matchHist then none
    else if xa == ca && xb == cb then some (xa,xb)
    else refine a b fuel xa xb

def isoDomains (a b : Rows) : Option Rows := do
  let (ca,cb) ← refine a b (a.size+1) (Array.replicate a.size 0) (Array.replicate b.size 0)
  return Array.ofFn fun i : Fin a.size =>
    (List.range b.size).foldl (fun w j =>
      if row ca i == row cb j then w ||| (1 <<< j) else w) 0

/-- Choose the vertex with the fewest unused images and constrain both
edges and nonedges to every remaining vertex. -/
def isoDFS (a b : Rows) : Nat → Nat → Rows → Rows → Option Rows
  | 0,left,_,f => if left==0 then some f else none
  | depth+1,left,dom,f =>
    if left==0 then some f else Id.run do
      let mut v := 0
      let mut smallest := a.size+1
      for i in vertices a.size left do
        let count := card (row dom i)
        if count < smallest then
          v := i
          smallest := count
      if smallest==0 then return none
      let tail := left ^^^ (1 <<< v)
      for j in vertices b.size (row dom v) do
        let free := mask b.size ^^^ (1 <<< j)
        let next := (vertices a.size tail).foldl (fun d i =>
          let allowed := if edge a v i then row b j else mask b.size ^^^ row b j
          d.setIfInBounds i (row d i &&& free &&& allowed)) dom
        if let some result := isoDFS a b depth tail next (f.setIfInBounds v j) then
          return some result
      return none

def recoverIso (a b : Rows) : Option Rows := do
  guard (a.size == b.size)
  if a == b then return (List.range a.size).toArray
  let dom ← isoDomains a b
  isoDFS a b a.size (mask a.size) dom (Array.replicate a.size 0)

end OrderTen.Decode

namespace OrderTen.Verify

open SimpleGraph OrderTen.Canonical OrderTen.Decode

def adj (p : Rows) (i j : Nat) : Bool :=
  decide (i ≠ j) && edge p (min i j) (max i j)

def graph (k : Nat) (p : Rows) : SimpleGraph (Fin k) where
  Adj i j := adj p i j = true
  symm := ⟨by
    intro i j h
    simpa only [adj,@ne_comm Nat j.val i.val,min_comm j.val i.val,max_comm j.val i.val] using h⟩
  loopless := ⟨by intro i; simp [adj]⟩

instance (k : Nat) (p : Rows) : DecidableRel (graph k p).Adj :=
  fun i j => inferInstanceAs (Decidable (adj p i j = true))

def childAdj (p : Rows) (s : Nat) {k : Nat} : Fin (k+1) → Fin (k+1) → Bool :=
  Fin.lastCases (Fin.lastCases false (fun j => s.testBit j.val))
    (fun i => Fin.lastCases (s.testBit i.val)
      (fun j => adj p i j && !(s.testBit i.val && s.testBit j.val)))

theorem childAdj_iff {k} (p : Rows) (s : Fin (2^k)) (i j : Fin (k+1)) :
    childAdj p s.val i j = true ↔ (expand (graph k p) (neighborhood k s)).Adj i j := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases <;> simp [childAdj,expand,expandedRel,neighborhood]
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [childAdj,expand,expandedRel,neighborhood]
    | cast j =>
      cases hi : s.val.testBit i.val <;> cases hj : s.val.testBit j.val <;>
        simp [childAdj,expand,expandedRel,neighborhood,graph,hi,hj]

def imageFn {n : Nat} (k : Nat) (f : Rows) (i : Fin n) : Fin (k+1) :=
  ⟨row f i % (k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def missing (i j : Fin 10) : Prop :=
  (618970019714747783169716278 : Nat).testBit (i.val * 10 + j.val) = false

instance (i j : Fin 10) : Decidable (missing i j) :=
  inferInstanceAs (Decidable ((618970019714747783169716278 : Nat).testBit (i.val*10+j.val) = false))

def checkEmbedding (k : Nat) (p : Rows) (s : Nat) (f : Rows) : Bool :=
  let m := imageFn (n:=10) k f
  decide (∀ i j, i < j → m i ≠ m j ∧ (missing i j → childAdj p s (m i) (m j) = false))

private theorem inj_of_strict {a b} (m : Fin a → Fin b)
    (h : ∀ i j, i < j → m i ≠ m j) : Function.Injective m := by
  intro i j eq
  rcases lt_trichotomy i j with lt | same | gt
  · exact False.elim (h i j lt eq)
  · exact same
  · exact False.elim (h j i gt eq.symm)

theorem checked_embedding {k} {p f : Rows} {s : Fin (2^k)}
    (ok : checkEmbedding k p s.val f = true) : Found (expand (graph k p) (neighborhood k s)) := by
  let m := imageFn (n:=10) k f
  have sound : ∀ i j, i < j → m i ≠ m j ∧ (missing i j → childAdj p s.val (m i) (m j) = false) :=
    of_decide_eq_true ok
  refine ⟨⟨m,inj_of_strict m (fun i j lt => (sound i j lt).1)⟩,?_⟩
  intro i j lt h e
  have bad := (childAdj_iff p s (m i) (m j)).mpr e
  rw [(sound i j lt).2 h] at bad
  contradiction

def checkPermutation (k : Nat) (p : Rows) (s : Nat) (q f : Rows) : Bool :=
  let m := imageFn (n:=k+1) k f
  decide (∀ i j, i < j → m i ≠ m j ∧ (childAdj p s i j = adj q (m i) (m j)))

theorem checked_permutation {k} {p q f : Rows} {s : Fin (2^k)}
    (ok : checkPermutation k p s.val q f = true) :
    Nonempty (expand (graph k p) (neighborhood k s) ≃g graph (k+1) q) := by
  let m := imageFn (n:=k+1) k f
  have sound : ∀ i j, i < j → m i ≠ m j ∧ (childAdj p s.val i j = adj q (m i) (m j)) :=
    of_decide_eq_true ok
  have inj := inj_of_strict m (fun i j lt => (sound i j lt).1)
  let e := Equiv.ofBijective m ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  let H := expand (graph k p) (neighborhood k s)
  let Q := graph (k+1) q
  have ord (i j : Fin (k+1)) (lt : i < j) : Q.Adj (m i) (m j) ↔ H.Adj i j := by
    change adj q (m i) (m j) = true ↔ _
    rw [← (sound i j lt).2]
    exact childAdj_iff p s i j
  refine ⟨⟨e,?_⟩⟩
  intro i j
  change Q.Adj (m i) (m j) ↔ H.Adj i j
  rcases lt_trichotomy i j with lt | eq | gt
  · exact ord i j lt
  · subst j; simp
  · simpa only [Q.adj_comm (m j) (m i),H.adj_comm j i] using ord j i gt

end OrderTen.Verify

namespace OrderTen.Data

open OrderTen.Decode

private structure Level where
  rowCount : Nat
  graphWidth : Nat
  graphs : Array Nat
  offsetWidth : Nat
  offsets : Array Nat
  actions : Array Nat
  bucketsLog : Nat
  indexWidth : Nat
  bounds : Array Nat
  entries : Array Nat
deriving Inhabited

private def level0 : Level :=
  ⟨1,
   0,
   #[0x0],
   1,
   #[0x2],
   #[0x0],
   0,
   0,
   #[],
   #[]⟩

private def level1 : Level :=
  ⟨1,
   0,
   #[0x0],
   1,
   #[0x2],
   #[0x0],
   0,
   0,
   #[],
   #[]⟩

private def level2 : Level :=
  ⟨1,
   1,
   #[0x1],
   2,
   #[0x8],
   #[0x0],
   0,
   0,
   #[],
   #[]⟩

private def level3 : Level :=
  ⟨1,
   3,
   #[0x3],
   2,
   #[0x8],
   #[0x0],
   0,
   0,
   #[],
   #[]⟩

private def level4 : Level :=
  ⟨2,
   3,
   #[0x31],
   3,
   #[0x1c8],
   #[0x0],
   0,
   1,
   #[0x8],
   #[0x2a34]⟩

private def level5 : Level :=
  ⟨3,
   5,
   #[0x34e2],
   4,
   #[0x9110],
   #[0x0],
   0,
   2,
   #[0xc],
   #[0xd64fdb5c]⟩

private def level6 : Level :=
  ⟨4,
   15,
   #[0xcb6666cc6d9044b],
   5,
   #[0x1760c20],
   #[0x0],
   0,
   2,
   #[0x20],
   #[0xa9737204d3e0]⟩

private def level7 : Level :=
  ⟨6,
   8,
   #[0x670f1a0e0d04],
   6,
   #[0x334ce0c1040],
   #[0x0],
   1,
   3,
   #[0x198],
   #[0x252a1514447451296762]⟩

private def level8 : Level :=
  ⟨10,
   10,
   #[0xcd4cd0f41d9901c0cc1b06808],
   8,
   #[0x9351231912121104020100],
   #[0x0],
   2,
   4,
   #[0xa9540],
   #[0xcdca489a657383ba403c86edc62691d1f11]⟩

private def level9 : Level :=
  ⟨16,
   36,
   #[0x66ccce5b307ccce5b003ccce5b21932ce5b30732ce5b00332ce5b22a0ecc5a0070ece5b08c06ce5920306ce5b203061e5b2060c319b3030c319b20306319b20306199b201020844b],
   9,
   #[0x10f59a651e4f1d8c8601b0a8502604010040200],
   #[0x0],
   2,
   4,
   #[0x105a460],
   #[0xf6beb4606d4d4366c411ddbd2b7ce7af41a85a57574340e4e00e3122]⟩

private def level10 : Level :=
  ⟨31,
   13,
   #[0x667ccde0bf03f80fc55c0be03f433407a19c03e00f251718b15581ee19403a1a4f820550b0746380d806a06401a00cc064010],
   10,
   #[0xd025d6516f535404e12c418fc3eca6230811ec6919c52128491242107c1d05c16054040080100000],
   #[0x0],
   3,
   5,
   #[0x1fe668d41c80],
   #[0xa2641f8a906d56188ae4012c3bbaeff63df473c2963fd557718e557696eba551e507218cea7472aef45985829ab1308024de1fbb58c49cf3f043]⟩

private def level11 : Level :=
  ⟨60,
   15,
   #[0x432c01d419a00f400e9144e189855301e7064803925110aa085382a700ee4c1a8634036052a0d129820b0381a701ce019803280c400c8018c0310061,0x667c07f807f007e19ba0df40be80fd00fb0a7015e017c0ab605ec07dc19a00f41a6730c25180571b05f28ba1570aae05dc07ba616],
   11,
   #[0x12e24047c5909210a1ec2d05807e0d41a0330640c0170120200240480500a014020010000000000000000000000,0x5a07feeb5b1351454714c71642a84f89b1081fc3bc5e8af15c2b84c0941241401d8380640a402000],
   #[0x0,0x0],
   4,
   6,
   #[0x3ce74c2fb2896585e552285100],
   #[0x95862544807ae6789eb54470b3ef516e2f2db49b0216122899096281c9eb0d2984a6821f661ede512f4cfe87206339e22c1365c8b582bcda6db918b776d226d0,0x612c86e71219393bd1f1f2654e18f64eb361f34f02457c40ebdc88348b555ad46db30cf262a4ba4399762560711d20aaac17648bb0caed8d]⟩

private def level12 : Level :=
  ⟨138,
   66,
   #[0xe0386464cb396c206006191932ce5920060186464cb396ca284500719324c5b08231401c64cb316c1284500719324c5b04511401c64cb316c114430071932cc5b04310c01c64cb396c015430071932cc5a0c201501c64cb316810500e051932ce5a00540381c64cb316800380e071932ce5b04610600c64cb2964906418031932ce5920060180c64cb396c814a51280732cc1b0054154601ccb316808a214070132ce4a00541501c1ccb316801500e070732cc5a0460984300ccb29649882180c0332ce592260864300ccb29648862190c0332ce59200e864300ccb3964028853e0070e441b005214f801c3b306c2049608c8c06ca59200e06a32301b396420500a8c8c06ce580,0xaa11401c1f31316c2286500707cc4c5b02259401c1733314c014e500707cccc1b00179401c1f33316801a0540707ccc84a00541501c1f33316820a0160707ccce4a02140581c173339680150160707cccc5a002a0581c1f3339280058160707ccce5a02140381c1733396801500e0707cccc5a00160381c1f33396800380e0707ccce5b0d80984300d3329649182610c03ccca592380984300d332964b182190c03ccca592c06864300f3339648982190c03ccca592218864300f333964806a190c03ccce59000e864300f3339640018060303ccce5b20320c86464cb396cc03832191932ce5b00060c86464cb396ca1400e191932cc5b08300386464cb396c01500e191932cc5a0,0x2d0a02d9b33390890a02a0b66ccce4a01420a82d9a33382801c02a0b66ccc84a0c280582d9b3339289028160a66ccce5a002a0582d9b3339280058160b66ccce5a20681501d9b3321280058540766cccc5a0c600581d9b33296820a0160766ccce4a04500581d9b33316800a8160766ccce4a00160581d9b33396833000e0766ccce5b0c500381d9b33316c10500e0566ccce5a00540381d9b33316800580e0766ccce5a000e0381d9b33396c1184180366ccca5924190600d9b3339648018060366ccce5b202b9802c1f33292830a2500b07cccc4a04280a82c1f3339281b06c00707ccce5b0651b001c1f33316c081ec00704ccce5b0055b001c1f333168014ec00707cccc1b0,0x1e07e659b33396023400f9966cc8c5b087003e659b33216c21400f9966cccc5b005403e659b33316800580f9966ccce5a000e03e659b33396c2060079966ccce59200601e659b33396c8330cc6666ccce5b3036331999b3339488058cc6666ccce5a200e331999b33396c0018cc6666ccce5b211a0d9999b1339400428366666c4ce5200360d9999b3339488038366666ccce520928059999b133928a0a0166666ccce4a202a059999b3339280058166666ccce5a2054039999b33316800580e6666ccce5a000e039999b33396c2060066666ccce592006019999b33396cad04280b468cce4a29430a02d9a333828a504280b668cce4a25410a02d9a33392890a4280b66ccce4a2,0xccccce659b33396ccccb339966ccce5b304ecce659b33386c007b339966ccce580016cce659b333968803b339966ccce5b0006cce659b33396ca1801f9966ccca58006607e659b33284001881f9966ccca180],
   11,
   #[0xfb1f63ec7d8fa1e03b8718a705e0941081f03c0780f01e03c04c098130240400801001c0180280500200400800,0x700e01ac3405e0ac158298520a01382604c0941101f83f0760e81c83301e030018020020040080100200400800,0x2a0540a7d4f29e4cc98d2da304608b10820a408808fc9772704d4959231f63d4730e61c83887105402804005000,0x70bc436e6c4d66aa94fe814ee9dad3152a5944e850f41df288480730c51762283f06b05a06c0d01a02c04807000,0x1e9a7daa73a640c5e05b08c0a403800],
   #[0x22d116c5b16c5ac0b02c0b02c0b02c0b02c0b02c0b02c0b02c0c5a01b900000,0x0,0x0,0x0,0x0],
   6,
   8,
   #[0x3e3d3b3a37363634302e2d2827252323211e1b1715131111100e0a0705030200,0x8a89888381807d7c797672706e6c66646261605d5a575552504e4c4b4b484441,0x8a],
   #[0xc40e5d21d3b9c7e405728012b89a4946aa4b1fc550e61b684f636b264c9a042ddcf1c4588857f940985215235973121661b7e9f7db57d5423f27aec8cf9f87e1168ad759196e1716,0x6cd577738c2ca59549f44aa413e0c90fd1401d8d9b483991e3ff2e975e70a686cd3ceb271f61b72146e8e91a82fb6016856444689b0438c43bf7633c39543db901bc2537f87d747c,0xfb18b2f4c5403c68317d84a4b11b79cdf56f08551ae20a0005c56ca44adad0b335715203300eff634aadca2818eae12576d155967c079b623f746fdcbc512d45599f747e14965c60,0x54dabd467e48de5e702b4fe572447866f96eb80a02923a11928463d4d13d9024011513351a605aa0df05426e265f9f8f977399d1be69c0929aa418b5ecf222e0d7b884dbc8338d1c,0xfd45f9e5db254b8a2c1ec842b1ea882b2e7fbb4c1674e]⟩

private def level13 : Level :=
  ⟨328,
   20,
   #[0x3c02c1302c3602b3302b0072b80c2a1c02a1302a1302910c2900d29007294501c4501a22819228152141402a130290e0340b8110a02a0a80c07130071300600d060070680a05e1003051030290340a00,0x2a430294320542103420344102a41029409823e4503e1843d1123d9123c4483c0293cc503b9143b02a3b00b3b052394143810a378053602a36414358053310a330343202a328143110a311c02f1032d,0x294f00b4f8054e20a4e0344d02a4d8144c20a4c02a4c00b4c20a4b02a4bcc04a4304a2c04ac3049c03492304920c4900d490154703c461624410b44103440394402a44029441134310b431034302b43,0xb5800758e4056228566c0556305548455405550315502a5501555aa054c1453414522285102a51015516605062850203500395002a5002950a504fa404f8504f8134f6504f6284f21a4f2124f02a4f,0x40c66003652a06301563540624a062d40614a06134061ca0602a06021460016600156000760aa05b9a05b8a05b6a05b6145b2a15b2215b0165b0155b0075b2055a80a590a15903859015592055801558,0x5306d5206d4946d1316d0316d0076d9a06c8a16c8a06c4a06c4146c4146b0a16b0386bc146a4056a0156a00b6a0346900b69c306881468428680156800b68c6067c286740a6702a6700b670076743066,0x157400b7402a7300b730077380c72003724847113171121710b1710b0710a87008570f806fc846f4856f4056f1856f0856f01b6f0076fca06e8a86e8386e8286e4846e4056e0856e02a6e0076e7206d,0x4287c0297cc507b4287b0527b0347bc307a4287a0157ac287940a7902a7900b79007794307840c78003770667601b7600b7600776003769847588475864751857508d750857501b75007758947481474,0x4308203182430810c3810c18105a810c1800588003180c307f4317f4127f4037f0717f0337f0317f00f7fe007e6107e4687e0b27e0337e0327e02b7e00b7e4687d0ca7d00b7da507c8d07c8507c4507c,0xb88007880038804e8704a870278700b8799086870868308607286071860338603286031860278600f8689485814850158500b850078586884838848288402a840078480c83003838c1828c0824c082,0x6668901b8900f890078900389199880278800f88],
   12,
   #[0x4f04f04c03102b02801d01c01b01b01b01b01b01b01b01b01b01b01b01b01a01a01a01a01a01a00f004004002000000000,0x6305604904903c03c03002e02e02302302001f01f01d01b01b01b010004004004004004004004004004004004004001000,0x16615814b13f13f13f13f13e12811d11d11211210e10c10c0fe0d40d00c50c50c40c405d04303502202000f00e00b008000,0x2032032031f91f91e91c31bd1bb1b71b21ad1ab1a71a71a61a61a61521121100fe0fe0f00e80e10d80af06701000d00b000,0x13413312812212011f11d11611311310b10b1000f50e90e90e10d20ca0a205b05805504803f02902801d01c01c00d00b000,0x19518717c11711110e0f90ed0df0d80d40c60c50c50c5099098095095095094039018018018018018001000000000000000,0x42e42c42c42c42c42c42c42c42241f41c41a41941840d2551ea1ae1a317115808006303a03402e02a021016014012012000,0x5d65c45b85a159959659655f5565544de4db4d34ca4a749d48948948941b41b41b41b3c036d13c0f80ad0a904e04e042000,0x3ec3d23cd3bf3be3bb3b83b73b73af30a2e92e72e32d129e28314113f12d09008c08907f07f07803903702701600d006000,0x9ac9578d48bb87885d7176df5c254d5215094d94a64974803e12761f71e51ce18216a1030a509207b03201801700a004000,0xf829c98c87836f66dc2490fc000],
   #[0xa6e1bcb790,0x7457972fc8062b7b60,0x53d1f9f9b7e6fcc0000000000000000d9e0000000000000000000000000000000000000000000000000,0x0,0x6ad00000006c9d93954000000000000000000000000000000000000000000000f3698a0f96789,0xf360000000003cd8000000000000f37e6fcdf9bf37e6c000f37e6fcdf9b000000,0x1e6c00000,0x3d980000001e6fcdf9bf37e6fcdf9bf37e6fcd80000000000000079b0079b0f3679bf373f67ecfd9fb3f67ef9bf37e6e7ef9bf37e6e7ef9bf37e6e7ef9bf37e6e7ecfd9fb3f67ecfd9fbe6fcdcfdf373f67ecfd9fb3f7cdf9bf373f67ecfdf37e6e7ef9b9fb3f7cdf9b9fbe6e7ecfd000000000000000000000000000000000000000000000000000000000000003cdf9bf37e6fcdf9b,0xabb6840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x0,0x0],
   7,
   9,
   #[0x27930944723110823e1e0e06c32170a44e27128903e190b85c281309848220c0401c0800,0x49a49208e45a1d0c8540a04f8793c9d0e471379b4d46733188c4602f974ba5b2d168ac52,0x7b3d5e2ef7539dc2dd6c35da8d166b2992c260b017cbd5c2dd6ab2582b958a85127d3898,0xa3d1e8d45a250a7f3c9e4e6673398cc25f2d93c92451e8dc62291388c360f0481bf9fafb,0x148],
   #[0x8407af8ce9449651d04855fcee3aa86718e72e7b05772bed91797ac7ab687e2e9b727765b2f18d8d500036000371a04d45ff62a5a61464fe55eca24bf0f9401d38608685eb383cf8c482c86f,0x77db6139e2c28402a320d5e018b70352f01e03991db919c5a39e2ca93708bfcf8982d941c2b9e61656215a678d5431495d85eb2f73a56072ef111037c2d7f60950e2f90a551348e508f33640,0xa791ad44579e5c486e65e57f19105fc9f04d063f0d796162979bb42ee78c951111ab9445a44e0b8760c47f0984b8a6035d8ece877fe8e52b0a8fd311210a943ea686cde49fdf0cc82169e11b,0xdee0223b87d2431aa07300ba4f8a5780d77cd05b199c630d2860c84b0316537ea955f7403f38aee0092bda201e00926ef9386c1d14e8640102ced948f45a9f68a2482c30e58e03dbba176252,0xe446a73b97c653af064c02896ab808425ab038d5e8f494d0819803031db814282ebd257f98a65aa32f596ac36d4e0a0cb0e76239d426275e484505899b7b6c69a433dd6a40a684366002e733,0x965fbc09d4411772b053110b7d057640a76c02f0cf7ff2567706298f47bd36990dfdc518bc478bdf98f2f0bc318ae1f9d59189a8bc04fdfa618b66c25c4cf86b9f0d586507d89f11555b3c87,0x544ddfe886db0f0053f1a64839b3a73636ae5ce8c2e00364003365e139d176521968528d6941c9d14f9213ec1cfc697378c54a8603593896f7095d63b3a68d492506742cb30d8c2394d278a1,0x8c845158063e57778c95409a244cada875e289fe4a0fe871cd87bbce2db154a39c11d0b0d8dfa0d9eed48b4162d7c7947449938821f21a4e28ea4227cc61a2546aa68ad0987e03a2104ea4b4,0x6984ec502c697ccd69ef18fe3b4bd518bd0834cce4bd9b495a604b6a91c893164b51c58ec0be7013bbd203fa22bef2bfc23afe3615448a40258bc47fa290813f55805b022263ced4f9cf3103,0x3c4d2df2cff93b8b676a320f943e801726b946285bae52538247ae45b228883a14c5e1539140906863ecd64d0cebd109899b8a2b4ad2a03c363f437fe4c55245f3857725971ba651c6b238d4,0x23e43bb42e465bdd90db31f04aa394fa2d06b6]⟩

private def level14 : Level :=
  ⟨859,
   22,
   #[0xe020f0c043cc220e8052390c20d4224354060d0890320148c80b4310290b6460210e0087c0020c6007b0061e09807b8401da1807600c1d618074c601d1980769801c1e007001a1b00386c206190e00600680c02880c0a202,0x81492604a491321242164908192407249014926860481069202164810291c206472851181824601c9180544501491041a421029082164230110440a4108190422a40ca00ff0a03f88a0fe20a3f0150fea043e8890f80523e,0x11518c4246301518c0526300d98c0166310918748060c281824286090917c0525fc2817b0285e90a1780165e40a16458053960141980503601404605061813d8064f31813c0164f00393e0184e1601384604e91212640849,0x1451a28246752019e5046642819958065528195180653091944646510d1944246504699406465015994052655411910a06414519050664141190434641059904066400d99348063c2818d4a06352018d4246332818c52463,0x9a01e4908792029e2908770189de90876a0a1db180759141d44827500a9d6a8074c601cd980731141c50526e10d1b80726e9281b64246d8681b60a06d4149b4c506d10d1b44166d0159b40526d2029b05146b9091a405269,0xc502224508800aa2314087c1421c02a87050a0a01481102a070287d1141f51907b4601eca0a7b2029ec4147b04a9edb007a6601e95807a2c21e890a7a2421e84947a1241e80647a0159e80547a00d9e802a7ad201e728079,0x821a5a0169615025800e925a02424228f160a3e4828e4a02391408ed802374808dca02370848d5a02354828d450a351408d120a357008c5502305428c110a3002e8c00b23000e8c16422c4908b110a2b14089910a2402c89,0x4502d8828b500aad6940b18d02c6142b18502c6016b160a2c482ab100aac4070af00aabf880ac6182ad308ab44a2ae1a0a5614294834a5c01a7c5409d22827002a9c20a26ca809a25026468099ca026302898250262a8096,0x4982f5062bd4182f4e40bd2982f4a40bd098af4062bd00daf402ebd007af400ebd018aef240bac142ea070bab202e6c20b9a0a2e5480b9aa02e2828b85a02e1290b84a02e1190b82502e002ab88a0add280b74502df280b6,0x6a0325940c94a4325150c942c325090c9054b2410ac9a8232010ac842831b050c524230c10ac3e2030b0a0c25903002a2c0f002fd680bf490afd240bf3202fc12abfd202fa4a0be828af9240be2902fb240bd7802f5a40bd,0x3b3f050ce406338850ce202b3bc00cdb04336430cd254334550cd150b34442cd0d433430acd05433400ecda14332250cc090b30150cc042b3090acb0c2b2c10acb003b2e850ca85432a070ca81432810acac24327080c9,0x642344906d1203b44806d10c334414ad1046b4410ed104334410ad1a90342842d0990342242d08903420c4d0811b41908d0290b4090ad0214b40842d004334010ad0d8033f240cf45433d118cf29433c950cf21433c150cf,0x43ba6640e8f0039b440e6c30398c42e6154398442e605439b240e5442394642e50d8394262e5094b94242e5058b94160e505439030ae3046b8c036e3590384070dfc09362242d8242360242d6058350150d2042b49f00d1,0x2293d8834f62093d8054f6014bd8016f6802bd5018f52053d600af40293d0054f480a3cc814f30153cc016f32053cb180f14183c4980f1c183c3006f02183c0818f0b103a6442e99103a60c4e9811ba5c40e9150ba4152e9,0x2143f4168fd02cbf40a4fdc02bf0850fcf003ec504fba603e6380f98623e6180f98253e5980f96183e4990f92243e4814f9018be402af9c283e3028f840a3de8a0f69283da1a0f68293da0a0f6809bda00ef66283d9850f6,0x24c180670601941805706005c1829905c604131090484a4120690401541002b04005c101950301cc0d60102019c095010142840750100428400d0100c283fc8a0ff2143fc052ff005bfed00fd9423f6500fd8523f5d00fd,0x708431c010c5184310650c418c310610c3084308710c0594300d50c01d4300730c019c300650c015c300530c005c301850af004261890905242406509005c1f1070691841a42106818c1a06106809c1909306405c1819506,0x260c448631106944418711060c4406711a41442191108614401831002c44006310e1843d8250f218c3c8250f201c3c0e30f019c3c0630f00dc3c01f0f7004384130e8514360530d805c354210d308437c010cd084330270c,0xd80481181203804831811fc6047b0191d860c748611d060c6c5051a21845c1831702c45c06317a6045a883168e045a183168604599811661845898316220c5880716018c5898515209450807132514480e31280644586111,0x8604a200f284e04a1191284604a10d12841c4a0195280154a00172882849d0a12741449f0a1264144980a52601a49b0512540549405525005c9400f2541849101924001c8e0352258048898122018c8a6032158048518121,0x8504b51412d40a4b402d2dc504b10292c050cb00712c003cb30292b402cac02b2b005cac00f2bc184aa0512a40a4a80552af004a7421297084a5461295084a50d1291194a4165290194a401729c604a2581288e04a218528,0x394c00b5300294c009d30019cc006330c384bf0612f430cbd0652f418cbd0432f4094bd0072f0394bc0e32f019cbc0652f018cbc04f2f007cbf2412ec804b92612e4904b91292e41a4b80e32e019cb80632e00bcb800f2e,0x8604d9061360194d8149351514d05033410c4d3181334184cc1c933062ccc18533060ccc14b3302d4cc185320524c8065324184c41833102c4c406331c284c20b1308294c2095308244c2035308054c10e1304184c104330,0x4244e5015390254e402b39005ce604f38807ce10e1380394e00e33801b4e0067380194e006338b404de505379404ddd01375504dd501374384dc54537150cdc147370514dc0e537019cdc063379604da381368614da18336,0x5cfc00f3f8344fa0713e8144f80553e003cfa0193d001cf50913c1194f04253c0394f00e13c02a4ec0953bf204eb4913ac244e90953a40d4e90153a1254e80b53a0254e804f3a007ce80173ac284e60a93981a4e602939,0x3d1201943001d0c33342033d0804f42007d0801742003d08007429245060b1418245044954102d50409d4102550404f41005d06321408585020e1408185000e340019d0006540018d0004f40007d021293f80a4fc02b3f,0x33334733351c04f4700fd1c03747007d1c01747003d1c00747046d1810b46013d1803746007d1800f468785160e1458185140e545019d1406345007d160d14481c5120514401551001744],
   14,
   #[0x9501ec06e01b8061018406101800530118046011803c00f003c00f003600d803600cc02600940200064016003c00f003c00f00080020000000,0x3f30f543a1045c0cb032c0a90270095021405d017405d017005b00d402800a002800a0023008c02300580160050007001800400100040000000,0x18805d01660580143046410203d40f503900e4035c0d702c809f027409d027408e020807901e40760180022006800d003400d003400d0034000,0x1ad06b41ad06b41ac06b01a606881a1062017a05c8164050c13604500dc036c0ce03040be02f00b702a80a9025c07d016404800ec034007c000,0xf303c00f003c00ec037c0dc03540d203400d0030c0bf02fc0bb02ec0ba02b408401bc06f014004300bc02c007c01e004400400100000000000,0x14304f013604d812d04981260464119046411704240ff03b40e903700da03640c202d80ab026808701b40630150052012002c00680070008000,0x1330480113044811204281060418103040c10303f00f703940a9028c0a2024c08c022c065014c04c012c03700bc01d007401000400030000000,0x12c047c11f047c11f04340d503200c802b00ac027c09f027c09f024808301d803500a0027009c027009c0270098026006000900180040010000,0x25a092024208a020407e81f207a01da06241760524134049c10c043010c04080dd026008b021401f004800e003800e003400000000000000000,0x28008fc224084c1d7074c1c606c41a4063c18f063c17f05fc17205c81720498124048811c045c11604580ff02900a1027809e027807800a4000,0x24908e0229087021c08701e6070815a0564155054013f04f410103c80e6037c0d903640d8032c07301b0058016005800d8028006c00e0034000,0x47610103f60f103c20eb836f0c482af0a7826d098c24308681f10784192051010b03ec0db035c0ca0248089012402a006c0150018005000c000,0x7571cc07301b1c66c10244000f503c70f1c3770ddc3670d8c3480d183460d103440d103180bb02b60a7029c0a0427209c827209c82650994000,0x20508001fb07e41e0071c19e0640190063c18f063c18f063817405d0174056814e052814904b80f203580bc02f00a201ec061018403a0040000,0x427104c41210383fc0f603d80f383ce0f203ba0ea43a30dd43550c242f80bc42ef0b602c40ae42ad0ab429f09c424b089c21805f80d00218000,0x10d03f40e9034c0bf02e40b902b00a302780820204081020408001e006e01b806e0180055014405100ec03b00ec02e00b802c00900220054000,0x3020b582c30ab829d0a4028209b8219081016f0538130048411203980d703100b702b80ae02b80ae02b806f019805e0144042007c0120018000,0x45a116843d10e043410c83a00e503860e183860e08382098025708cc226089021d068817d05641110440110041c0f6039c0e7039c0de0218000,0x3240c8031e0c783090c0c2e60b942e50b942e40b902d70b282ca0a382870920223083418c02dc0ab027409a0214081020007001bc04e00e4000,0x2ed0b8c29309c423908a81d204ac128046c0f203b40e7035c0b102bc0ab02ac06201840460118046011803800ac025008c01f004800e0034000,0x3070c1c3070c1c3070c143040c103040c102f70bd82f60ba42e90a342660998266092822c07d01b106740c202bc0a9028807a01c80510094000,0x6b21a24666195c5c715ec56611103e10f7c3cb0ecc3b10ec03ae0d6031d0bbc2ce0b2025507141c4070c15504b80c1008c00500000000000000,0x1c506bc1a20654193063818905f0155053814d052013b04e8132047411d045c1150454115045411502f008d020c06b0178051014001a0008000,0x63e18c861f187861c183c51b11a84410fec3fb0ec033d0c583160b602bf0ac8287096023f06a418505fc16705600f203580b202040640104000,0x9bb26ec9bb260893424d093124c493124c491723bc8e623088ba22dc8a818004d910983e30f3c3c00d742fc0b7418502d407800dc0180008000,0xa6d28489f027bc9ef18b858416105841610584138048610883be0e4c3250bac24e09381cc05f816c047804b00cc03100c400000000000000000,0xa321e0e50f52f74284e8e31c4bc12d20b292ae4a8627bc80d1bc86a916844c211f84440f883b905400d1016003f0080000],
   #[0xcdbaa3d51ea3aaa2d474000036f4000005a64,0x32bcbdb15adad6d6b57a7643b21d6b6b5b5adb21af4eb5f5afad7d6beb5f5afad7d6beb5f5adad6d6b6b5b5adad6d6b6b5b5adb21d90ec875adad6d90e7475adb21d90e7475adad6d90ea8f5adb21d90ea8f5adad6d5feb5b5a9ad5d6beb5f5afad7800000032bc55fd5ab000000000000000000000000015ad048d400000,0x516c00000bac8088784e8c0005d667ae13a3742ceec013a307538057bc00000000000000002a8e001547002eb263d,0x221e08878013a313bb1393443c4a4813cf15a66988a7b3cf0001706002e0c0000443ec860000000000000887800000013f72c86,0xa1e80009d1802882d31a21d104aa38000000d31698806988a209a62d310,0x2e66205a000239a150d0000000000000551d85a0507cad2000aff0000f3710f000000baf80,0x2022000000000000000000000110f0027460000000000000000000000000000000221f2ad0000,0x88781a62aa3ce8d13934c4d3134c57539d1b4c4698b4c621f10f698c43e21ed3113dd201200,0xb5b01ce65ed06988000000000005d7c00000000000000001a6200000000000000000110f9d1ce8cd3100000001ec2110f88dbda5ed353b06f4813a369887b4b4c43da575f0bafce8c110f,0x8fac7d63eb1f58fa90655478fa8551d547aa38110f0551c095d14f707ba8110f50e40253f30fa20d2c4000000000153b4e8e747547aa3ce8dce6b8300000d31000000034c41a620000000006988d3100,0x154706988d3100000000000000000000000000081d80000000000000059d4000b30800000000000000110b0000000b8a8000000000002a8e7cdba3800000000887b524000698ce8d10f,0x11f58fa80006988000006988000023ea0011f50000000ba9dd64f373a300d310002226000047d51f547d4000000000000047d423eb1f58fac7d400000000000000000023ea00004a98047d40,0x4c36ebf75f887b4c621e0000000000e736f0c43da62de1739b9c5ce2d31738b9c5ce2e73739c43da62e71738b9cdce710f698c43e21f10f887b9c5ce2e71738b9c5ce2e71739b9cdb32e71738b9c5ce2e73739b785ce2e71739c43dce310f738b9ce21ee71887b9c5a620003526217353887a21ed317389ce2e73739975f01a8710504a5800000006988000000000000000000001a62d3100000002d6ee1e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x16430000000000b21dac609218d74ef635d90c000000000000000000000000014dfa92a8c747b887c43e21f10f887c43e21f3a38faca752baa9314829d18,0xa9c80164300000000000000000000000000000000000000000000000000000000000000000000016b1016b10000000000000000000000000000000000000000000000000000112789dc49c824c12624e0000089d800000000000000000227600000000000000000044ec0000000000000000000000000000000000000000000000000000,0x50fc0000000a9c80000000000000000000000002532000000000535c00000000000,0x8b28000000000000a9c800002c86054e4029325264287e02c860000000000000000000052bc029ea054e400000000a9c80000000000054e40000000000000000000b038000000000000000000000000054e40000000000000000,0x2ede0005dc6ee776f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001773bb99773bb99773bb99643b21dac4000002d6200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x15e6000000000a4fdd8c000000000000000000000000000000000000000000000000000000000000000000000011930000000000000000000000000000000000000000008c98459400008d480004594000000014810000000000208a00000000000000,0x16b1000000097a8000000000000000000000000000000097a8000004bd4000000000000000016b100000005ac6d636b10000b588000000000000000000000000000016b1ab996b1a2c800545c1165,0x29df6b1b58dac6d636b1b5880016b1b58dac4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ac4000000000000000000000000000000,0x5ac6d636b1b58dac6d6237c9be416b1b58dac400000005ac6d636b1b58dac6d6205ac6d636b12d625ac56b15ac6d636b15ac40005ac6d6200,0xe0f5ac6d620010610000000000000b588000000000000000000000000000000000000000000000000000000000000000000000000000000,0xb588b58800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051880000000000000000000000000000000518800000b5885ac42d62a310b5885ac42d636b1b58dac4000000000000000000000000000000000000000000459400008b2800000000000000116500000000000000b588000a3d97580000a3d25d600000000000000000000000000000000000b58dac546200000000000000000000028c4016b1000146216b1,0x5ac6d636b100002d636b1b58dac6d636b1000000000000000000000000000000028a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ab980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b37800002cde000000000000000000000000000000005d7c0000055ccb37800005d7d57300000000000016b1000000000000000000000000000000,0xc8306418c83641800000000000000c8306418c836418005ac4b58dac59065ac6d62c83b58b20d90600000000000000320c1906320d9060016b12d636b164196b1b58dac400006418320c641b20c002d625ac6d62c832d636b1641dac5906c83000b5896b1b58b20cb58dac59076b1641b20c0000000002d636b1b58dac6d636b1b58dac6d636b100000000000000000000000000000002d620016b10b5896b1b5884184830c1840b588b58dac60c3061830c1840000000000000000000000002d636b1b58800000000000000000000000000016b1b58dac60c200000000000000000000000000000000000000002d636b1b58dac6d636b1b58dac6d636b1b58dac6d636b1b58dac40000b58dac6d636b1b58dac6d636b1b58dac4b58dac6d636b15ac6d636b1b58dac6d636b1b5880dda00000000000000,0x0],
   8,
   10,
   #[0x1745d16c57150521384b12445110400fc3a0dc310ac2809822084200781805c150440d0280700c00,0x2f8bb2d8b32bcaa2a4a22809e26c982488d2288a220852087e1ec7a1e0751d0731c8711b06719461,0x46116451114450c42107419013f0f93e0f33c4ef3b0e93a0e738ce1378db360d3348cf32cc9318c0,0x62d87615825fd7d5e5775b96b599645815e559535414c519434f93b4e9384d1314b52a4a1234851a,0x86a1584a0e82606801fe7ddf57cdee7a1e5779dc759d373dc8709bf6e1b66c1ae6a9a3675986558f,0xa12829f6789d6719b66c9a26397e5e96a569464c92a4a91e46912418ee398da368c6308ae2688a21,0xbe2f4bc6f0baeeab9ee2b6ed8b5ed3b42cdb26c5b02bcae2b5acaafaaea8a929da6695a4a8fa3a88,0xd6756d534fd3f4bd2744d0f3ccdf34cc32dca723c7b1bc6316c5312c4711c430dc2305c0b01c06fc,0x35b],
   #[0xf691eb272db6a978e2c681a81e46ea6c2813026fbe1355d5e99c187beb4ce27dce27cbb4f6b9a7fa9db39594047cea5e9733d4c634810d2317bea90ff180699a4044e93947a8286761343219c74ec13,0xb2fe3f330da2084b5e47c1bc618a9ade839a05bc541a7528e01e295016b3395a5c148f5c12e65f7d29cd2259f5896a70875828236f56866d12ca0ebde6c02eda2b362e4e1f2de4e1224b9ed04aab95f,0x9399b6949a9383ddc322b2280a335870ec5b31cc0902ea8e2158d88275600b231db9c9fe73b30e5b0462d3019d5b5fa7d0ddd24b08de432d436489aa85d3a4a4c7578745ac3b743207b5d98809488092,0xb19672794344f25b6e3f22a336c8067fe674d45f26e52e5c99f485098f47dc6c95d6573fa8fe868b1321fff20f04dde461c2b82fdaa2f18aa997f965afc3867671b4e306f25fb194dc45090146cf0e5a,0x13a4b9d0af8b74dfacecea0406df51fe575c19340e72db3315b3313d1e93358e5498890a73f996e8bcac37bd28254a3deee118295618bb59e3b7b8fff572fb861cd1d8d43f48ab711e569e7b239481f3,0xcce86eb998635a7f58cca8ca4cc2a66a6514343ab4c2d910021ea16990806104b86ef317d22c04b7618b42ab03c36b95b159b80d0b645da857ce1673d1a446c6404ddcf1e192024bf2ec456e12c9bc4c,0x734cec302c766ce43570e44da3a1ee5bdc67a92f04f0ed96bc84a453c619c18e26340446aaccc611988fb296324bd5df8115e5052235ef0b5be216b57b94af8d0352a97c81ca349b6591b0d30533944d,0x9d729cc554391236c8f261e697ce624c088eb9ebe119388126255161688b7d007296f8f290413e27f745608319c5a7be11550d340bcf0163090e82d0532e004742e2f1b267061f40369a38b58b3f8d7a,0x71ea15e29615e226c16fcd1354f8f43e341f69998aeaf76d0e1866b360a6a66201d05810c203a5a9d5144ab862c244f9002f27a76e517429ccb2e88ac66d45f59a28add50e4f50e4ed197636952d4753,0x7f9a5d88d67c26e8b1396e10ab052b1aa46e0194c9f49f1b31aaa63c26601af05c12e5df06993e6873106bd481f000f26e596ea025c80e696d8f9181d5ab69fa854ce2f5c623e3e1b11acd60e4948f4e,0x7b1e7290d49065df25b5a5d3d9e9379e90f9e90b9e87174049d9eb8099d2ad4144b354c168401860321ffd11eab057b6ec703ff092d256619e0cc1af6352422479fb2ecc12cfb4821136c1426a35da4c,0xce587c9dc1c1d71b19d8ec498bf8558e01cac530a95054e33a02e0abc19cbc1961f94c28d21fbd11bc041a281f4caf97bd7facc9fdfa3edfa07fe94edf8d3b2cc30658fed169830edc78a10e46fd406b,0x6e6054bd9593d144531445312df6659bdfdd6c66f2d89300a5e54155863702dfb01586120c2d98a807c3314336bb2669e0919a48796f1d3f9d0091b724991649c882d07aee0b1647b1946454356eddb1,0x610655e2fa882c6ffeaa9a69dc39a3288e76103046b1040ad905ee4bc1e3bc1e14b562ec89e28c6855308db2bd57e41aad84aad83e88e38eeea7123ac9214c59fc0ad5c710d2dc48551ae221ed2d0ec4,0x40dd37219740e9f8e0acf762465e18775f8531855c92ded09cb86dad12b17ac08642261f9f4e09423d101d77217e2872827495e03049bd2b0b8fa03cec73ecdf0abf4f89b8f14aca268c77493332e6ff,0x566bab34dc97b443ba539a6486fddb8bdd4878cf0e0a0ca5537942ad72fcfcd7906eb01fea4efe5e5f0fcb6c01d7b3d8631e3eb07659e5a9177110e076b2402ea07ee1aeaf18826d775ac7e6e7577670,0xe01f0ce9639b1513b0ae92c4606c19a774f2e68d058cdb5c95ce08266d5b03893614251f755f16a5de941f78ab192f5b4a1d5a1adddd201904eace3dd663511508a7735e3b0fc36b3cae4d3c5f63c0bc,0x5fdc48293fcd8b2bb08c8b8395cf287e4d16e929c18e6f608670ee9bf538301323d917d9c1d7a31a1a746caf0c1de8a16e6dafcd935ae725e9c97e360fd8bef848546541ca25b51c0c44e46082210339,0x10c2bdd03189ec8fdebb1ba0c50cdf57350a3ead82694edcf73874a909b83ed8eb311fc2096a52d58ca882cddc694d76383ff2933f90f375f0b052d30e48e510be5f2dfee40b99e6f4612e29c24d5732,0x734c11507fb9c73856f414eb29e958e0d257c0726a2bf51556cb9507b22a92a10c0cdb260d8ac6cbbb8a7534783f076756ee7b7274c2eb2c1cb5d9ba9d72cfcf02499d6499d5dd98ae6af7c6a1e7506d,0x8f5a65788328009b12d6cb9f1cb9ddf541e1aed16fda16157846d6cbeb0df3a559111d66adbc224a6bcc079863882a78ade87f1904dd4bc7835c741606a3416604d3cde470c989e81c9d13392c25d9ed,0x7f74b68af666d1a878bd9453b488faf98ee2ece8f22e3a2682805001ff5754d45f0c846172ef296d7c0c5b6b23cd27aa265c1c061b5a1200dda7b9ac82250966177c527bad0c66edc3660dfddc5391b4,0x2426496e064b9f9601d12640cb4f2aef827cd4005cb37f75f5238aaf4c8f5e40d8472b0c9ec5f9e259b1c66a9b3de580974cbb9c3a9d19474c470b5265a4756db92bd57802ab431a0b94d5754c87f447,0x7e66cfa851d5829c98176172664e9aa64f9c287cfd29834136484cac004272ea25f209bfc05df0b5b9ee69e2b7c39ce1954fe813e7a564baa8985d660ccb6caf38e7a920c18ce4cf52a87e1135a2e66a,0x22837e3832a0345c8a281409bfeaed151827a11c021473a08d6812abe07d4d9619e5312a4344131640300b3a77d9910b32ccc46ae195e9dd53c238ef4ae78265bb6c99e48a8cb76015e8572ae7eb7f3c,0xaa215e79727acfda780af6a2bb6d1801454644443d01ba62de6fa3c6f897c4af0951e68f1b217c59f6afb8e2a896d49bef3495f1f2cdfe7bd0d00abe08e42e75ae4e5ab2286abc45cd857df556e96946,0xb5e0e838fe685bfde0bade443b7e790611bbbd7ee8d1e751026a4ad75c9dc92efe74b1af85ea0811f9b043e6ca42ddf64dd716cf0b3c5a4c83ef8200c2f59c46f220661]⟩

private def level15 : Level :=
  ⟨2227,
   105,
   #[0x25402162168a360038266262d0040a10b10b651b000813333168090aca0015220d800e0b9998b4188221400a9946c00703cc4c5a084170a0054ca360038166262d030a185002a651b001c1f3131681105c28015328d800e059898b4045461400a9806c007078c4c5a022830a0054c23600383c6262d0451111402a651b001c0f3331282850882815328d800e059898b4154044480a4946c00705cccc1304852224052ca3600182e6660182309112029651b001c0713304c0185889014b28d800e018998260406203244810e500705cccc1105032460381b01308601a6652c93181803130c60864300d33296489c0c0189863043218069994b24c1850c0d0301a180c03ccca592112286068180d040601e6452c91980630360406860300d33296484c83181b060341018069914b241c818c0d8301a180c03ccca59250c066068180d0c0601e6652c918c0330360406860300f3329648c301981b020343018079994b24c605300cc301a180c034cca592270298066180d0c0601a6652c929803c0330c06860300d3329648c601e019820343018069994b24028814784014853e0070e441b0,0x33018618068320c01b326652c91860c30c034190600d9b33296486c0618601a0c03006cc9994b2431830c300d060180366ccca59218c18078068300c01b366652c970806304034180600d9b332964a8c0318601a0c03006cc9994b24c1818c100d060180366ccca5921b00c618068300c01b326652c944890291426c1b000c1733306c10298148a1360d800e0b9998360818842c509b06c00704ccca1a010c42162c4d8340038266650d065000391626c1b001c1733206c320401c8b1360d80060b99903612c000e4589b04c00705ccc81b089100722c4d83600182e6640d843040391626c1b001c1723206c10c101c891360d800e0a998036001c80e4589b06c00705ccc81b0850a860216d8340038266652d0099143010b6c18001c113229680431a18085b60d000e099994340818842c429b06c00704ccca1a010c4216216d8340038266650d0026210b10b6c1b001c13332868060c28501cb60180060b999030006083040e5b06c007074cc01b0f200072072d83600383e6640d822140390316c1b001c17332068050a01c81cb609800e0b999034006080e40e5b06c007074cc01b0,0x1050424c518a00302b36666218442802a628c500380d9b3331282a40014b1442801c0ecd999836110900a58a31400e0566cccc130a900036c510a00703b3666629014a001b6288500381d9b3131480a1200db1442801c0acd9998a4010d006d8a31400e0566cccc5200234036c518a00703b36266280548000b6288500381d9b3331682214005b1462801c06cd999894094261400ab1400e0366c44c5a08a130a00178a00701b362262d030a185000bc500381d9b3131681284c28005e2801c06cd8898b4010d614002f1400e0566cc4c52063030280178a00703b32666250242981400bc500380d9b33312828c090a005e2801c06cc99989412180b033011841803664cca592803a5818608320c01b326652c140192c0c304190600d99332964a00b96061820c83006cc9994b043604b030c10601803664cca5920b425818608320c01b326252c92580cc0c304190600d99332964840b66061820c81006cc9994b0586008c30c10641803664cca592c00c4618608320c01b366652c94980830c034190600d99332964a003618601a0c83006cd9994b2491830c300d064180366ccca592,0x868036ca18a00702b36626290040a01b650c50038099b3131482282c2831462801c0acd9098b61041e1418a31400e0766c84c5b0802f0a0c518a00703b366262d0400f850628c500381d9b31316c0a82c2831442801c0acd9098b6001ce1418a31400e0766cc481b092094a0c510a00503b364262d84016a506288500381d9b313168185052831442801c0ecd9898b60a2829408a21400e0766cc4c5b029414a0c510a00703b366262d80924a506288500281d9b21314c30c050931442801c0acc9998a60a0a28488a2140060566cccc4303051424c500a00302b366662181580a12628850038159933314c0a1250931442801c0acd9998a6114111418a31400e0566c84c5b080a8ca0c518a00703b366262d04016650628c500381d9b313168185032831462801c0ecd9898b6052819418a21400e0766cc4c5b0084cca0c518a007023366262985a00292628450038159b23314c049414931462800c0acd81988601490a498a31400e0566c8cc5308094414c518a00702b366660d0142422a628850038159b333148042c11531462800c0acd9998b0000d88a98a31400e0566cccc520,0x10694a10270a00503b366262906180612813c50028159933314c3028309409e280140acd9998a61460184a04f1400a05664ccc53080a4c250278a00502b366660981580612813850028159933314c2c40119409a2801c0acd9990a61620086a04d1400e0566cccc520a3004350278a00702b32666290158021a8138500381599333148021a10d409e2801c0acd9998a41620084a04d1400e0566cccc530a90011b0270a00703b36266288211808d813c500381d9b1331440ac0046c09c2801c0ecc8998a20320823604f1400c0666c4c451009480570278a00702b36626090043402b813c50038159b3330482212014c09e2801c0acd999826181421419431400e0766cc4c5b08a090a0ca18a00702b364262d84406850650c50038119b31316c3900141b2862801c08cd9098b602420a09943140060566c04c5b00a08504ca18a00702b364262d8070821a650c50038058b113148021a10d32862801c0acd9898a4100e080d9431400e0466cc4c490e010036ca18a00703b36626290450801b650c500380d9b113148060500db2862800804cd9898a40146006d9431400e0366c44c500,0x8920026c618c00b03b36645290404a01a630c600581d9b332848048500db186300280ecd8994a40125006d8c3180160566cc8a5200920036c618c00b03b36645290006401b630c600581d9b3329482c4000ab1823002c0ecd999494111400558c3180160766ccc84a0882802ac618c00b02b366652504054015630c600581d9b3321282038d2024243002c0ecd8990b4168042100c5180160766c4ca1a0a5029080558c00b039362642d0518141402ac600581d993321281212a0a01463002c0acd999084110563000571801605664cca4a0482b18002b8c00b02b326652505181228015c600581d9933212812c066060a22802c0ecc9998940414a0a59832000e0766cccc1b000e4072cc19800703b366640d80515250428cc0038159b213168112886830066001c0e8c9898b6086843418a33000e07664c4c5b0086a1a0c519800702b326262906024829628c800381d9b33304c0829414b1464001c0ecd999836041498a18a32000e0766cccc1b0202cc50c519800703b366662d0081a20b628cc0010119b3331602412560409c280140ecc9998a60942294204e1400e0366c44c530,0x8065b00c608c00b03b366652d0402ad806304600581d9b33292818c06c031823002c0ecc9994b4014536018c1180160566c8ca5a080c9980c608c00b03b32665290402acc06304600581d993329280d8066031823002c0ecc9994b4066033018c11801607664cca5a00a29980c608c00b02b324652d06a00ac02308600581d99332968340456011843002c0ecc9994b41202ab018c21801407664cca5a06301580c610c00b03b326652d02b00ac02308600581d9933296814c056011843002c0ecc9994b405602b018c21801607664cca5a02055580c610800b03b3266525054105846308600581d8b13296805842c231863002c0ec58994b4100d12158c3180140766c4ca5202b0090ac610c00a03b322652d0090a485630c600501d9b1329680cc012531823002c0acc9914b4016409298c31801605664c8a5a0b010490c608c00b03b366452d04490032630c600581d9b3229482484015b1863002c0ecd899034052400ad8c2180160766cc881a01214056c618c00a03b362640d0490802a630c600581d9b132168398000db1863002c0ecd9994a41242006d8c3180160766c4ca520,0x5400ec298500b05b3666725044838a0016c28058299a3319089241c5000b61402c14cd198c844806488404b0a0160a66ccce002892314002b8500b01b3464725042918a0015c280582c9a3239281248c5000ae1402c06cd191c9404a86280057020160b268c4e4a0214314002b8100b05b346272500583228015c2805809993311282248c50003e1402c06cd191c940ca0628001f0a0160b268cce4a0a30205000f8500b05b326662500079828007c280582d9b33212018a0c0a32000b0a80ecd199894120288a3900058540766cccc5a0820d090d818c00b03b324452d004348c86c0c600581599322948303046036063002c0ecc9994b41202a301b031801407664cca5a08889180d818c00b02b326652d044148c06c0c600581599332968020a10536063002c0acc9994b40e020254b0118016076644ca4a0c901b008608c00b03b366652d06410d804304600581d9b33296830c068031823002c0ecc9994b4112436018c1180160766cc8a5a08861b00c608c00b03b366652d04414d80630460058159b33296820346c031823002c0ecd999494101936018c1180160766ccca520,0x69011429410500b05b34667051202a8a16a0c280582d9a3338280b40450b5041402c164d199c1458a02281a830a0160b268cce4a2c051140d418500b05b3466725144828a06a0c28058299a33192888a045035061402c16cd199c9441208905a830a0160a668cc64a2d2016004290500b05b366672516802b802148280502d9b333928b0a058030a41402c16cd199c945210ae018520a0140b66ccce0a29051700c290500b05b366672514822b806148280502d9b333928a0165c030a41402c16cd999c84500aae018520a0160b66ccce4a06281700c290500b05b346672510942b806148280502d9a333828b14055030a41402c164d199c9452a02a818520a0160b268cce4a29105540c290500a05b346632512b00aa02148280582d9a3339288b8055030a41402c16cd199c9445a02a818520a0160b268cce4a22a81540c290500b05b346672515a002a1614428058299a3338288ca0150b0a21402c14cd199c14411088858530a0160a66ccce0a288a002ec298500b01b366662100542017614c28058299a333808222100b30a61402c14cd999c045114001d8530a0160366cccc4a0,0x305182982802c0b333366672512580984c30016038998913296830062506a02a0850164d199c9452500d03501504280b268cce4a2cc01028940a821405b3466725160848144a05410a02d9a3339288485aa0450214840164d099c9403a0410f2810a0280b268cc64a20b060879408521405330663251468100bca04290a02c9a333928a01580565021485016cd199c940320c02f2810a0280a668cc64a2c50054194085214059346672512a80b40aa08280582c9a3339288502d8025041402416c9199c944092ec012820a0160b428cce0a06c034809410500b05b346672510883a404a08280502d9a3319288b80ca035041402c164d199c9444506501a830a0160b268cce4a26c030849410500b05b3466725117018426a08280582d9a33392889c0c2135061402c164c199c944450e109a830a0160b668cce0a22283084d418500b05b346672513280b406a08280582c9a33392882135a035041402c104d199c8458a02285a830a0160b268cce0a2c051142d418500b05b3466705156000a16a08280582d9a333828a248450b5061402c06cd191c144d8022852820a0160b668cce0a2,0xa0c001e9292100b333362652404a4000f494928059991b1339200831007a4a48402ccccd8994100098803d2524a0166646c4ca080948000e9292500b332362672504070007494928059999b1321282248c90003c9402c4c8d891c94052059026820a01626468cce4a28216c213410500b33234267250402b6009a0828059991a3339282014b004d041402ccc8d199c94472058426800a01626468cce4a22906c213410500b1323466325114816109a0828058991a3339288095b084d041402ccc8d099c94004ad0526820a016664684ce4a02502a811430500b331346670510b814148a1828059989833382884b0a0a450c1402ccccd199414404e50522860a016666684ce08200768291430500b3333466704000374148a1828059999a333808ba000a4050c1402ccc4d191c14480d25222860a01666268c8e022006d2911430500b33134647011402b1a0c14016059991a33392812c08d060a00b02c4c8c199c9448d046830500581666468cce4a2807214382802c0b3333466704126810a1c14016058989a33382890a1850e0a00b02ccccd199c144058c2870500581666668cca0a2,0x42850628292100b3333426505140a2720494928059191b111928a00739024a49402c8c8d899c9404a81c81252420164606c44e4a21c80e409292500b2323626725102a2720494928059181b111928ae0009824a09402ccc8d899494516014c12524a016264644ca4a28214a609292500b33236265250400e530494928059991b132928192029824a49402ccc8d899494409894c12524a0166646c4ca0a28940a409292500b1323622725140a2520494928059991b1119288d20098a4a09402ccc8d899414409884c52524a0166646c4ca0a2ec000369292500b33336267211514001b494828059999a133908a52000da4a49402ccc8d899c845242006d2524a0166666c4ce42282840349292500b33334267011410a01a494928059999b1339080c2100da4a094028cccd899c044450806d2520a016666684ce02214c00369292500b332362652110a4201b494928051991b133808813100da4a49402ccc8d8994044050806d2524a016666684ce022948002e9292500b332362672104150017494928059999a13310808a100ba4a41402ccccd099c04009c005d2524a0166646c4c8420,0x71002a26402500b230362232514381e001301280599819132928a0315a029849402c4c0d89941449602d014c24a016260644ca4a2c029242a612500b332362650516108920530928059991b132928a92004aa9849402ccc8d899494138002554c24a0166646c4ca4a0421412aa612500b332362652500270095530928059991b1321282e0089024a09402ccc8d899c94552044812524a0162646c4ce4a299032409292500b132362672514483920494928058991b131928a051c9024a49402ccc8d888c945005e4812524a0166646c4ce4a2801f2409292500b332362672501e01920494128059991b133928b03078024209402ccccd899494504a3c012504a0166666c4ce4a280c5e009282500b333362650512260f00484128059991b132928813278024a09402ccc898994844098bc012504a0166646c4ca0a2c901a409282500b1323626725144a0d20494128058991b113928a05169024a09402ccc8d888c944c9034812504a0166646c4ce4a23c01a409282500b332362672511580930494808058991913292889c049824a40402ccc0c899494580520c5252420166666c4ca0a2,0x34015010a06c1b33330226290425048501b0360d1991b133148052824280d81b048cc8d8998a40290921406c0d8346646c4ce12012a090a03606c1233334266290090a48501b0360d1999b13394826080c280d81b04cccc5899ca400c2861406c0d8366662c4ce52090a010a03606c1333336266290425008501b0360d9991b133148115085400381b06ccc4d1898a408a442a001c0d83666268c8c52042a215000e06c1b333346662902851038007036099999b33214810c881c00381b06ccccc9910a4081c40e001c0d8366666ccc852020699419400141b333346672902290948ca000e0d9989a323948270045465000706ccccd1998a404a822a32800383666268c4c520252115194001c1b3313464629011508a8ca000e0d9999a333148081a45465000506ccccd1998a4188202a72800383666628ccc120a14015394001c1b3333462609010b00a9ca000e0d9999a30304800a5a8245400706cccc509982410a860a1210038366626c44c52002a705090801c1b3333426609022a0b20620928059181b113928815159039049402c8c0d888c944083ac81c824a0164640c4ce4a0,0x82a3c0030a06c1b333142662904149e001850360d9998a1339482007f000c281b06cccc5899ca4025478006140d826666284cc52010a7c0030a06c1233316266090084be001850360d1998b1338481e00b040c281b04cccc5899ca4025458206140d826666284cc5200886c1030a06c13233162670900171608185036099998a13214800a9b040c281b04cccc50998240f0048606140d8366662c4ce52010b243030a06c133331626628005432181850360d9198a13384800ac90c0c281b06cccc50998a00054c8606140d836666284cc12002a243030a06c1b3331426629006822a11850360d8188a13184834081108c281b04c8cc5899c241f0006146140d8366662c4ce52012a030a30a06c133331426629005501851850360d9198a13314802290c28c281b06c8cc5899824011086146140d8364662c4ce12002a030a30a06c1b33314266290000e1851850360d9998b13394800d00540c281b06cccc40898a4005402a06140d836666284cc520c0a000e30a06c1b3331626629041500071850360d9998a13314808b0a1404280b04ccccd0990a402a0d0a02140d8246626c4c4520,0x3d90990806c1b333362672802680521c840360d0981b1338489121290e4201b068cc8d899c2444a41487210098346606c48e12224a0a4390804c1a332362660910c90521c84036090991b1238488548290e4201b048cc0d891c24558012172100d8346666c4ce520a0a090b90804c1a3333626629028424858840360d1999b1338481121242e4201b068cc8d899c24029412172100d8246646c4cc520148490b90806c1a332362670900852485c84036091999b133048312004364201b06ccc8d819ca4521402172100d8266666c4cc520021410b90806c1b333362672904851b00485036091999b1331480528d8024281b048cc8d8998a40290ec012140d8346646c4ce12004b360090a06c1a332162662800253b004850360d1991b1330480528c9024281b048cc8d8998a400d464812140d834664684cc52004a724090a06c1a3323626609001599204850360d1991a1331400129446242813068cc8d8998200058223121409834666684ca500e800a5090a06c123323626629001500a84850360d1999a13314820a8003a4281b068cccd0998a4121468006140d8266662c4cc520,0x4c8264190806c1b232362672916c001218840360d9991b133848a448890e4201b04ccc8d891c24512444872100d8362646c48e122823224390806c1b332362670812e011218840360d9991b1338489448890c4201b04ccc8d891c2449a044872100d8362606c4ce122492224390806c1b132362470912243121c840360d9991b1338488548890e4201b04ccc0d891c2440d0c4872100d836664684ce122021624390806c1b332362670904483120c840360d8991b131948970083144201b06ccccd899ca44990418b2100d8364646c4ce52206860c590806c1b332342670910153062c840360d9999a133048a148811e4201b06ccc4d891c245046408f2100d8366666c4ce102816204790806c1b333362070912e010238840360d9999b1338489340811e4201b06c4c4d899c244890c08f2100d8366646c4ce122148604790806c1a332362670910943023c840360d1999a13384881a1811e4201b06ccc8d099c244046c08f2100d8366666c4ce100021e04790806c1b33336067090010b023c840360d9999b133848001e811e4201b06ccccd899c004214b2132100d8246666c4cc122,0x448410fd0006c1b33236067090220a087e800360d9998b03394804a8043fc001b04ccccd0198a40245021fe000d8226666c0ce520121810ff0006c1933336067290090a087f800360d1999b033948042a043fc001b044cccd8198a40214821fe000d8246666c0cc12006a010ff0006c1b332340662900344087f800360d999120339480185043fc001b06cccc5819ca40095021fe000d8366644c0cc520049410ff0006c1b332160670900246087f800360d999130338480121043fc001b06ccc8d819c240043821fe000d8366666c0ce520c48010dd0006c1b332360672914842086f800360d1999b03384880860437c001b06ccccd819ca452050217e000d8226666c4ce52084a010bf0006c1b332362662904244085f800360d9991313394800a8042fc001b06ccccd0998a400428217e000d8366666c4ce5205c02a4110806c1b332362672912c815208840360d8991b1339489241a9044201b06c4c8d898ca454a050862100d8346626c4ce122852284310806c1a331362470914903320c840360d1191b133948a44199064201b0688c8d898ca45042cc832100d8364646c4ce520,0x10a5909f0006c1233336266091011ac84f800360d9999b13394000876427c001b06ccccd819ca40042b213e000d8366666c4ce5208430907f0006c183331646728131024837000340c1999b2339488483241fc001b060cccd919ca44c02901de000d0306666ccce520128880ff0006c18333344672900906407f800360c1999b2339480407203fc001b060cccd999ca40c00900de000d0306666ccce522100c807f0006c18333366672914c02186f800360d1998303394892040c36c001b06cc4c1819ca440c3061be000d8366660c0ce522103814bf0006c1133334267080014a0a5f800360d9999a1338480503046fc001b060ccc9899ca002038237e000d8306666c4ce50004c411bf0006c1b33236265080024208df800360d9991b13384000f0046fc001b06ccccc0894a000588237e000d836666684ca10002c011bf0006c1b33334265280014a08df800360d9999a133840008d046fc001b06ccccd899ca01830021fe000d8366666c0ce520c0a010ff0006c1b333360662906030087f800360d9999b0339482428043fc001b04ccccd8198a41094021fe000d8366646c0cc520,0x6c011a03606c6633234265280034208d01b036331991a133840008d04680d81b198cccd899ca000c2806c06c0d8cc6662c4ce520c1810249082341b33336267280604281248411a0d9999b1338401121c0924208d06ccc8d899c2014094485210468366646c4ce100c06df01f0006c1b333366672911908f80f800360d9999b13394884857c07c001b068cccd899ca40206be03e000d8246666ccce500102df01f0006c1033336667291080ef80f800360c1999b33394804057c07c001b068cccd999ca40201be03e000d8306666ccce5220295f01f0006c1b333342670900136f80f800360d9999b233948808d7c07c001b06ccccd899ca00043be03e000d8366666c0ce5200215f01f0006c1b333362672906046c84f800360d9999b133848a5204427c001b06ccc8d899ca452812213e000d8326664c4ce5229085109f0006c1a333362670914806884f800360c1999b133948a3206427c001b06c8c8d899ca450913213e000d8366644c4ce5228485909f0006c1b332362670914240c84f800360d9991b13394884856427c001b068cccd899ca40241b213e000d8306666c0ce522,0x405202801601c07ccb3666725036018c043081801a65993329648f00c6021800c00d32cc9994b2426063010c20600799664cca592016b18086103003ccb326052810e004c043081801a6599332964a4c0c1820640c00f32cc9994b2520660c1032060079966ccca592630306081903003ccb326652c9198183040c01801e65993329648430c1820640c00f32cd9994b24c18600d032060079966ccca592600f00681903003ccb366672c9186180340c01801e659b3329648007c01a0640c00f32cd999cb2100610c1032060079966ccca59210c086081903003ccb366652c94151e00185036331998a13314802a8f000c281b1988cc50998a40114f8006140d8cc4662c4cc120e100c4230a06c462331626709078002a8185036331198a13314838401540c281b1988cc50998a40094e4802340d8cc6646c4cc100f00064211a06c662323626708001b00b108d036331999810284006210c280d81b1188cc5899c240154061406c0d8cc466284cc5200a8430a03606c6623314267090035018501b036331990a13314801850c280d81b198ccc5899ca40190823406c0d8cc4646c4ce100,0xc14185185001c07ccb366262d86026c28c2800e03e659b33314c164061441400701f32cd9998b60a2830a20a00380f9966cc4c5b0504985105001c05ccb3666629818a0c28c2800e03e659b31316c0c2861461400701f32cd9998b6024930a30a00380b9966c8cc530114985185001c05ccb366262980854c28c2800e02e659b333168041261461400701732cd9998a6001530a30a00380f9966cccc5a000a585185001c07ccb366660d80036c28c2800e03e659b333148000b61461400701f32cd9998b41940114b0a00380b1966cc4c53020708a585000c05ccb366262080d04452c2800e02c659b21314c14c020d41400701732cc9998a4040a106b0a00180b9966cccc420205082585000c05ccb366662180824412c2800e02e659b33314c305001561400701f32cd9898b4120a00ab0a0038079966cccc4a0c14005385001c07ccb366260d86024029c2800e03e659b33304c2412014e1400701732cd999826001480a70a00380f9966cccc1b0c14001785001c07ccb366262d0602800bc2800e03e659b3331282414005e1400700f32cd999894040610290280180b9966ccce580,0x304a02785001405ccb3666629808a5013c2800e02e659b31314c0432809e1400701732cd9990a60215404f0a00380b9966cccc520106a02785001c05ccb366662900825013c2800e02e659b33314c008d809e1400701f32cd8998a2001d404f0a00380f9966ccc852000ca02785001c07ccb366642980037013c2800e03e659b3331482c50803e1400701f32cd9898b61614401f0a00380f9966cccc5b0590200f05001c07ccb366662d828a100782800e03e659b31316c0c12803e1400501732cd9998a60249401f0a00380b9966c8cc530114a00f85001c05ccb366262980855007c2800e02e659b333168041a803e1400701732cd9998a40209401f0a00380b9966cccc530006e00f85001c07ccb366662906c0085082800e03e659b31316c328062861400701e32cd9898b60b4031420a00380f1966cc4c5b052098a105001c05ccb364262d820a2c50c2800e03e659b31116c105062861400701f32cd9898b6074031430a00380f1966cc4c5b01a098a185001c058cb364262d80914c50c2800e02e659b213168048262861400701732cd9098b6020d31430a00380b9966cc4c520,0x4b020a585001c078cb326262982501052c2800e03c659b31314c10d082961400701f32cc9898a60829414b0a00380f9966cc4c53031420a585001c07ccb366262980d05052c2800e02c659b21314c049282961400701732cd9098a6020d414b0a00380b9966cc4c52003320a585001c07ccb3220628800b5052c2800e03e659b303148003982961400701f32cd989026124141430a00380b9966c84c5b08a0a0a185001c078cb364262d82501050c2800e03c659b31316c105082861400701f32cd9898b618c0004f0a00380f9966cccc530c30002785001c07ccb326662986108013c2800e03e659b13314c2cc0809e1400701f32cc9998a610c2404f0a00380f9962c4cc530831202785001c07ccb322662984119013c2800e03e659b1331442084809e1400701f32cd8998a61016404f0a00380f9966cccc510801602585001c07ccb366662982c8101382800e03e659b33314c14c0809c1400701f32cc9998a60a28404e0a00380f9966cc4c530470202785001c07cc93266629820a5013c2800e03e659b31314c1013809e1400701f32cd9998a60628404f0a00380f9966cc4c530,0xc30002b86002c07ccb326652504890015c3001603e659b322928242800ae1800b01f32cd999094134061410a00580f1966cc4c5a08a130a085002c078cb362262d0350185042801603c659b31316830c040a21400b01f32cc9998940c6060510a00580f99664ccc4a05a028a105001c078cb366262d828a145082800e03e659b31316c248292861400701712cd9098b61041c9430a00380f8966c84c5b080aa4a185001c07c4b366262d04017250c2800e03e259b313168125092861400701f12cd9898b6026149430a00380b8966484c5b0032a4a185001c07c4b324062d04a050d0c2800e02e659131316c210986861400701f32cc9898b6098043430a00380e99664c4c5b049421a185001c07c4b326262d821a10d0c2800e03e659931316c045286861400701732cc9898a6020d43430a00380b99664c4c520016a1a185001c07ccb326062904059052c2800e03e659b313144202982961400701f32cd9898261012c14b0a00380f9966cc4c13080160a585001c07ccb366262982d0105282800e03c659b31314c164082941400701f32cd9898a60a28414a0a00380f9966cc4c530,0x330186186002c07ccb326652d01860c30c3001603e659b332968064861861800b01f22cd9914b4022530c30c00580b9966cc8a5a0112186186002c07ccb366452d00870c30c3001603e659b332168042a61861800b01732cd9990b4020530c30c00580b9966ccca5a000d986186002c07ccb36665210006ac30c3001603e659b332828003361861800b01f32cd9994240018b0c30c00580f9966ccca1a0005d86186002c07ccb36665210002ac30c3001603e659b332928198026421800b01f32cc9914b40c6013210c00580f99664c8a5a04b0099186002c078cb326452d021884c8c3001603e6599122968098426461800b01f32c48914b4046213230c00580f9966448a5a0230499186002807ccb326412d011284c8c3001603e6599122928084526461800a01f32cc9904b4194011230c00580f1966cc8a5a0aa0089186002c078cb366452d05108448c3001603e659b122968044822461800b01f32cd9914b40205102b0c00580b9966ccca5a0c30006386002c07ccb326650d06108031c3001603e659b1328682884018e1800b01f32cd899434122400c70c00580f9966cc8a1a0,0xd80009506002c07ccb366452d05d0104ac3001603c659b3229681a8082521800b01e32cd9914b40c4241290c00580f9966c48a5a05a0209506002c078cb366452d0250904ac3001603c659b122968128082561800b01e32cd9914b40862412b0c00580f9966448a5a0421609586002c07ccb362452d0198104ac3001603e659932296808c482561800b01f32cc8914b40264412b0c00580f99664c8a5a011a209586002c07ccb366442d008b104ac3001603e659b302968044882561800b01f32cd9914b4021c412b0c00580f9966cc885a000ce09586002c07ccb36645090006504ac3001603e659b322948360046041800b01f32cc9994b4198033030c00580e99664cca5a05c0198106002c074cb326652d02188cc0c3001603e659913296810c166061800b01f32cc9984b4086033030c00580f99664cca5a03c0198186002c074cb326652d00c10cc0c3001603e4599332968040a66061800b01732cc9994b4186030c30c00580f99664cca5a0c12986186002c07ccb366452d02c80c3083001603e659b33296814c061841800b01f32cc9994b40a2430c20c00580f9966cc8a5a0,0x2d1d018a00a8078cb342242506500428c5005403c659b3131682a8021462802a01e32cd9898b4140290a31401500f9966cc4c5a002d00b38a00a807ccb342002505c00052c5005403e659b313148242802962802a01f32cd9898a4182820150a01500f9966cc4c5a0c04900a8500a807ccb3666629030a180542805403e659b3131681052c02a1402a01f32cd9898a40005e0150a01500f9966cccc5a08293c000a40a807ccb342262903c01e0005205403e659b3131480618f0002902a01f02cd9898a40b8053020c00580e99664cca5a0805638186002c07cc93266525025811c0c3001603c649933296800a58e061800b01f324c099434130443130c00580f916644ca5a0882a18986002c07c8b322652d040550c4c3001603e6599132168202386261800b01f32cc8994340b8043120c00580e996644ca5a04c0218986002c074cb322652d023810c4c3001603e649913296810c886261800b01f32cc8914b404c243130c00580f996244ca5a0225218986002c07ccb3226525048150c0c3001602e6599332968130086061800b01d32cc9994b4086043030c00580f99664cca5a0,0xb4021080160e007ccb362642d04a8188400b87003e649b13216800acc42005c3801f32cd0990b00c6040d002e1c00f99664cc84a062120680170e007ccb36264250286103400b87003e659b33212800cc81a005c3801f32cc891090000ac0d002e1c00f9966ccc84a0c0500540170e007ccb366642501600b008d085003a659931316c082858046840001d32cc9898b604286a011421400f1966cc4c5b01a035008a10a0078cb366262d80435a8045085003c059b313148328042822842801e32cd9898b6181421411421400f9966cc4c5b021410a08a10a007ccb366262d8550105042885003c659b31316c2680c2821442801e32cd9898b6114161410a21400f1966c84c5b0820f0a08510a007ccb364262d8401785042885003e659b3131681a80c2821442801e32cd9898b6022861410a21400f9966cc4c5b084925018a00a8078ca166262d02501280c5005403c659b3131681e0085202802a01f32cd0898b4098042931401500e9966844c5a01c821498a00a8074ca342262d00a50e80c5005403c651b313168043874062802a01e32cd9890b402143a031401500f1966cc4c5a0,0x202e0268d10c007ccb36644290006501346887003e659b32214c000d809a3443801f32cd9910a21940202d1a21800f1966cc885a0c2110168d10c007ccb362442d0602880b46886003e659b322128321006523443801f12cc9110b4090903291a21c00f89664888520c0c00928910e007ccb366402d8009204946887003e659b32016c208c019a3443801f32cd891022046080cd1a21c00f99664c8013021240668d10c007ccb36640098101a03346886003e659b322044008d019a3443801f32cd8910221b0000c81a21c00f9966cc88530a3000648d10e007ccb32644298509003246886003e659b32214c268001923443801e32cd9910a6102600c91a21c00f9966cc8851081240648d10e007ccb36640298401a03246887003e659b3221443014015a3443801f32cd9910140a4100ac1a21c00b9966c8881a040540568d10e007ccb36644050119002b46886003e65993220683210005a3443801f12cd9910b41818002d1221c00f9966cc885a0c0500168d10e007ccb36644250518000b46887003e6599322168000b005a3443801f32cd9910b41882230002e1c00f99624cc85a0,0xa0c00168d112007ccb366442d0406800b4688d003e659b322128000b005a3446801f32cd9918b4106278000c83400f996644885307803c000641a007ccb366442982413e000320d003e419b32214c0219f0001906801f00cd9910a60026e20d1a21c00f9966c88059000b71068d10e007ccb364440c8005788346887003e659b2220680027c41a3443801f32cd9110360006e20d1a21c00f9966c88859021464608910a007c4b366002d8405321046887003e259b32206c121090823443801f12cd9910b6082448410821c00f8966cc885b0aa020628910e0078cb366440d8510503144887003e659b22206c208a818a2443801f32cd9110340428c0c51221400f9966cc001b021420628910a007ccb366040d8206103044887003e659b32216c2a80809a3443801e32cd9910a614c0404d1a21c00f9966cc88530a2120268d10e007ccb362442983c0101306807003e659b32214c1a80809a3443801e32cd9910a60b08404c1a21c00f8966cc8853058020260d10e007ccb36644298118301346887003e659932014c084a809a3443001f32cd9910a40406c04d1a21800f9966cc88510,0x60c00d489112007ccb366442d0116006a46889003e659a322168083403523444801f32cd991094041901a91a22400f9966cc8852020c40d48d112007ccb366440d0016806a4688d003e659a122128003503523446801f32cd991014000d81a91a23400f9966cc8c52083040748d11a007ccb32640290003603a4688d003e659b3221480a3001ca3444801f12cd991036041880e51a22400f9966cc881b003280728d11a007ccb324440d000720394688d003e659b32206c003301ca3446801f32cd991026170000cd1a03400f9966cc881309a000668d11a0078cb366440981c200334680d003e259b32204c00c5019a3446801f32cc890026006180cd1a23400f9966488013002940668d11a007ccb3424409800660334688d003e659b32204c20c401923446801f32cc8910a6042900ad1a21400f9966cc0c12020c40568d112007ccb366440d0007202b4688d003e659b322068002b015a3446801f32cd991834000d80ad1a23400f9966cc8c120b8000528d01a007ccb366460d850a002946885003e659b30306c2052014a3446801f32cd981826001480a51a23400f9966cc8c1b0,0x2289c208d012007c4b344462d81142e1046809003e259a32306c00b270823406801f12cd1110a6181838011203400f9966cc885b0802d4608d112007c4b366442d03420a3046889003e259b32216c161051803444801f12cd9910b60418a8c11a22400f8966cc881b0d8010640d112007ccb36644298650083246889003c659b32214c300541923444801f32cd9910a6134020c91a22400f1966cc8853080350648d112007ccb36644288154083246889003c659a32214c08a441923444801f32cd0910a6194020c51a22400f1966cc881b0c2090628d112007ccb364440d8106083046889003e659b32216c28a030823444801f12cd1918b6105118411a23400f8966888c5b080a4c208d11a007c4b366460d840166104688d003e259b323168204921823446801f32cd9900b6100590c11a23400f9966cc885a068408708d11a007c4b366442d8306043844889003e659b32216c0a3021c23444801f12cd9910b6001990e11a23400f9966cc8813080341648d11a007ccb3444428801640b24688d003e659a22214c203102523446801f32cd991034101281291a23400f9966cc8c1a0,0x20ab4208d110007c4b366462d01053a1046888003e259b32306c0828d0823444001f12cd9918b6030868411a23400f8966cc8c5b000e74208d11a007c4b366440d855010134688d003c659b32314c2680c09a3446801e32cd9918a61142604d1a23400f1966c48c5306a030268d11a0078cb366462981d018134680d003c659b32314c0e10c09a3406801f12cd9918a60700604d1a03400f9966cc8c5302a830268d1120078cb34646298114981346889003e659a12314c08a1c09a3444801f32cd1918260450604d1a22400f99668c8c530184b0268d11a005c4b366462980c218134688d003e259b32314c00a9c09a3446801f32cd1918260052e04d1a23400f9966848c13001ab0268d11a007ccb3664629000678134688d003e659b32204c002dc09a3446801f32cd9918220015e04d1a23400f9966cc8c12000a70268d11a007ccb36646098004f8134688d003e659b32304c001bc09a3446801f32cd9918a40006e04d1a23400f9966cc8c510c281c208901a007c4b346462d84144e104680d003e259a22316c1a1070823406801f12cd9918b6070838411a03400f8966cc8c5b0,0x320886201e0340cccb364650c0106443100f01a076659b33284004c221880780f03332cc919430026090c403c0781d99664cc2180118486201e03c0eccb366610c0086243100f01e076659b332860282120900780e03732cd999c200209104803c0781b9966ccce500100c80601e03c0cccb366672c000e207100f01e07e659b310860043101980780f03b32cd999420124100c403c0781b9966c8ca180832006201e03c0fccb326450c0418403100f01e07e6599232860242100d00780f03b32cd999c200610806c03c0701d9966ccce100304801e01e0340dccb366672800412e00e000d003e419b32316c204985130846801f12cd1108b6001e42898423400f89668888490430a052c211a007c4b324460d84027e000680d003e659b32314c2007f0003406801f32cd9918b60f0078001a03400f9966cc8c5b0a2824208d112007c4b346462d84107a104688d003e259b22316c200bd0823446801f12cd9918b41003e8411a23400f8966cc8c5b0228b4208d112007c4b344462d81143a1046889003e259a32306c08a0d0823444801f12cd1918b60418e8411a22400f8966cc881b0,0x512186006603c07ccb36645080290843103301e056659b132840140521881900f02b32cd999420006290c40cc0781d996644c2100030c86206603c0eccb3246108042480c103301e07e650933084000c106081980f03f32cc9984200a2080cc0c80781d9966ccc210030c006606603c0fccb36665080098203303301e076659933084000c501981980f03f32cc898420006180cc0cc0781f996648c2100030406606603c0fccb326610804b0183000f01e07e659b33296024c0c1800780f03f32cc9994b01220e0c003c0781d9966ccc2580870386001e03c0fcc9326652c04181c3000f01e07e65993329600c03e1800780c03332cd9994b00260f0c003c0781d99664cc2580118786001e03c0eccb366610c00887c3000f01e066659b3309600441e1800780f03b32cd9984b00218f0c003c0781d9966ccca180104f86001e03c0cccb366652800807c3000f01e066659b3329600033e1800780f03f32cd9994200018f0c003c0781f9966ccca180006f86001e03c0fccb366652806300c1200f01a06e659b3339400c1260900780d03732cd999ca0144110c403c0681d9966c8ca180,0x500d98106003c0cccb326652c02182cc0c3001e07e659933096010c066061800f03f32cc9994b0078033030c00781e99664cca5801c0598186003c0e4c3326652c00a06cc0c3001e0666591332960041366061800f03332cc9994a00201b3030c00781999664cca580c30186186003c0fccb326652c02980c3083001e07e6599332960144161841800f03b32cd9984b00a01b0c20c0078199966ccca580130586186003c0eccb326612c00886c30c3001e066659b330960040361861800f03332cd9994b0001b30c30c00781f9966ccca40000cd86186003c0fccb366650800036c30c3001e07e659b33294010c1260e1800f03b32cc9984b0022091070c00781d9966ccc2580100c80786003c0cccb366652c06180031c3001e07e65993328602482018e1800f03732cd919430122400c70c00780f9966cc8a18000c406386003c0fccb366650c0601840340301e066659b33396004a203883880f03732cd1084301060c0300cc0781f99664cc2100c30186006603c0fccb326650806018c3003301e07e659b332840244141801980f03b32cd9984201060b0c00cc0781f99664cc2100,0xc0c11809810c00fccb326652c056010c043086007a65993329602301c6021843003d30cc9994b00d8063010c21801e99664cca58063031808610c00fccb326652c0618080c43006607e6599332840300340621803303f32cd9994200860e0310c01981f99664cc21000a085040b40cc0f8cb364050802e014c083001e07a659933296014c0a6041800f03f32cc9994b00029d3020c00781f99664c42500510688306003c0eccb366612c025811c0c3001e07c649933296011c08e061800f03f324c9994b00241c7030c007819992648ca580530218306003c0fccb326612c025810c1c3001e07c659933096010c1860e1800f03f32cc9984b00281c3070c00781999644cc2580104e18386003c0cccb3266128001c30c1c3001e07e65983308600031860e1800f03f32cc998430128143030c00781b99644cca580900e18186003c0cccb326652c046030c0c3001e07a6199332960130086061800f03d32cc9994b0086043030c00781f99664cca580d40118106003c0fccb326652c06600cc0c3001e07a6599332960170066041800f03d32cc9994b00a8133020c00781b99644cca580,0x8a130a005401d998cb362262d0450585002a00eccc659b2131682280c2801500766632cd9898b4105261400a803b339966844c5a06a030a005401d998cb366262d030a185002a00ecce659b3131680828c2801500766732cd9898b4005a61400a803b33996684484a0014b0a005401d99ccb36626290600a82802a00ecce659b333168082841401500766732cd9998b4014101480a803b331966c84c520a14205000e01d99ccb366262d844a182800700ecce259b31316c20d0c1400380766732cc9898b6102960a001c03b339966cc4c530814305000e01d99ccb366262d8402782800700ecce659b33314c2007c1400380766732cd9998b60c1460a001c03b339966cccc5b000ab05000e01d99ccb366662d0201880a00300acce659b333960002a01500380766732cd9998b41801a03203001b339966ccce5922c016011830c00f4cb326612c066004c08c186007a65993309602b00260460c3003d32cc9984b0100d4c063021801e98664cca5006c036009810c00f4cb326652c01181b004c086007a65993329600700d8026043003d32cc9994b0198023013021801e99664cca580,0xcd0d107001d99ccb36644098006486883800ecce659b32214c002b43441c00766732cd991034196020e20e003b3319664cc85b0c30907107001d99ccb324642d8318083803800ecce659933216c124841c41800766722cd9910b6082520e20c003b339966cc885a02b0107107001d998cb326642d810d083883800ecce659b32216c083841c41c00766732cd9990b6006520e20e003b33996648885a001a907107001d99ccb366442d0005c83883800ecce659b332160002b41c41c00766732cd999034001520e20e003b339966ccc85a0009d07107001d99ccb366640d8001e83883800ecce659b332160283006541c00766732cc9110b4146000aa0e003b3399664cc85a0a14005507001d99ccb366242d040a802a83800ecce659b312128003401541c00766732cd9990941418002e0e003b339966ccc85a080d001707001d99ccb36664250250105082800eccc659b31316c105082841400766732cd9898b6194021420a003b331966cc4c5b041410a105001d99ccb366262d8105082882800ecce659b33316c2a8082801500766632cd9898b4134061400a803a331966cc4c5a0,0xcc0118107001d994cb326642d846108c083800ecca459933216c10c046041c00766732cc9990b61b4021a20e003a331966cc885b0ca090d107001d998cb364442d8650086883800eccc659b32216c2a8003441c00766632cd9910b6130821a20e003b138966cc885b08a410d107001d9984b366442d8446084883800ecce259b32216c221243441c00766712cd9910a6110821a20e003b338966cc885b080c109107001d99ccb366442d8402686883800ecce659b32214c1a8043401c00766632cd9910b60c6021a00e003b3399664c885b04b010d107001d998cb326442d8218486883800ecce659922216c10c043441c00766732cc9910b6082521a20c003b339966cc885a041250d106001d99ccb366402d8209086883000ecce659b32216c100b43441800766732cd9910b4074021a20e003a331966cc885b02b010d107001d998cb326442d8146086883800ecce259b32216c086843441c00766732cd9910b6011921a20e003b338966cc8853003290d107001d99ccb324442d000d486883800ecce659b322168004b43441c00766732cd9900b4001b21a20e003b339966cc88430,0x230218507001d99ccb324642d804550c283800ecce4599232168014c86141c00766732449110b20036430a0e003b339966488859000ba18507001d99ccb324642c000570c283800ecce6599232068002a86141c00766732cc9190b4118143020e003b3299644cc85b04c0218107001d994cb326642d821810c083800ecce659933216c2868803c1c00766732cd9910b6141c401e0e003b339966ccc85b0630200e07001d99ccb326642d8258100783800eccc659933216c11c0803c1c007667324c9990b60861401e0e003b33996648c85b0430200f07001d99ccb326642d8210700783800ecce659b23216c082a803c1c00566732cd9990b40035401e0e003b339966cc885a000ea00f07001d99ccb36664290005d00783800ecce659b332160002a803c1c00766732cd9990b40007c01e0e003b339966ccc8580470138107001d99cc9326642d821849c083800ecce649923216c028a4e041c007666224c9190b4086123220e003b33996648885b0430119107001d99ccb326442d806148c883800ecca4591322168029246441c00766612cc9110a6003523220e003b3399664c885a0,0x2904650d001d99c4b3424429834200b206800ecce259a22214c20c401943400766732cc8910a6005200ca1a003b339966848853000c80650d001d99ccb36644298642000b86800ecce259b3231682a10005c3400766712cd9918b4118463000e003b3291664cc85b08c0318007001d994cb326642d836018c003800ecca659933216c3c0016001c00766632cc9990b61c800b000e003b3319664cc85b0b40258107001c998cb326642d858412c083800eccc659933216c150096041c00726632cc9990b606a04b020e00393319264cc85b0052a58107001d998c9226442d000d52c083800eccc659932216820078e041c007667324c9990b6056047020e003b3319264cc85b0238238107001d99cc9306642d805151c083800eccc449923216800e28e041c007667324c1190b6006547020e003b33992648885a0e40018407001d99ccb324642d856010c283800ecca659923216c170086141c00726532cc9190b60982430a0e003b32996248c85b04c0218507001d994cb324642d822890c283800ecce648923216c0b4086141c007665324c9190b60470430a0e003b33996608c85b0,0xd2014210d001d19c4b366462d84940a1086800e8ce259a32316c20a250843400766712cd1118b6090828421a003b338966cc8c5b028414210d001d99c4b366462d86c2086886800ec4e259b32316c321243443400766712cd9918a6190821a21a003b338966cc8c5b0c01d0d10d001d99ccb366462d83c0086806800ecce659b32316c1a1043403400766712cd9918b6091821a212003b338966cc885b040c90d109001d99ccb36644298206286884800ecce659b32206c103043442400766732cd9910b6070821a21a003b138966cc8c5b028c10d10d001d99c4b366442d8142086886800ecce259b32316c086843443400766732cd9918b6011921a21a003b338966cc8853002c90d10d001d99ccb3444429800d486886800ecce659b323168003343443400766732cd991026001921a21a003b339966cc8853000ad0d10d001d99ccb366460d0004e86886800ecce659b32306c000f43443400766732cd9918b00005a1a21a003b339966cc8c5a078004640d001d99c4b36644298342023206800ecce259b32214c02c411943400766612cc8910a6015208ca1a003b3309668488530,0x60c306000e02d99ccb366652d04421c0006800ecce259b32316c2032f0003400766732cd9910a60f0078001a003b339966cc8c5b00827c000d001d99c83366462d84901a1006800e8ce259b32316c1e00d0803400766712cd9918b60e4068401a003a338966cc8c5b068434200d001d99c4b366462d82c20e1086800ec4e259b32316c121170843400762710cd9918b6015138421a003b130966888c5b00a85c210d001d89843346460d80036e1086800ec4e259b3231483c0011803400766712cd9910b61a4028c21a003a338966cc885b05a014610d001d1984b366442d82504a3086800eccc259b22216c121251843400766712cd9910a60908a8c21a003b338866cc885b048414610d001d99c4b366442d81980a3086800e8ce259932216c0ca051843400746712cd1910b6064028c21a003a338966cc885b02b014610d001d9984b326442d80584a3086800eccc259922216c02c151843400766610cc9900b6005528c21a003b33896688885a002894610d001d99c4b344442d80074a3086800ecce259b322148002b51843400766712cd991034000da8c21a003b338966cc88520,0x608401e01c03999ccb366670c010c200f00f01ccce659b331860007200780780f66732cd9894a00038803c03c07b339966cc42180049b24012802d99cca06267251020d900094016cce6583133928883449844a00b667328d899494401b24c225005b339946c4ca42200d526112802d99cca36265050004e930894016cce651b132828302344a44a00b66732cd899c145805a25225005b339966c4ce4a240c912910802d99ccb3626521112c0894894016cce641b133928b04341a44a00b66732cd898494516020d225005b33196644ca4a2830906912802d99ccb320652512064834884016cce659b132908902341a44a00b66732cd89941445a020d225005b329926c4ca4a2258106912802d99cc8362652510066834894016cce659b132808802741a44a00b66732cd899414081180ce25005b339966c4ca0220b0406712802d998c332261011400f8a0015016cce659a33392800a6c5000a80b66732cd019c941805205005405b339966ccce4a0838302801602d99ccb30667251302981400b016cce659b333928a2c0c1800380b66632cc9994b4106260c001c05b33996644ca5a0,0x1c40e201e03d99ccb366210c0418803300f01ecce6599132840204c01980780f66732cd9914200c1800cc03c07b339966ccca100218406601e03999ccb36661080106403300f01acce659b33284002c101980780f66630cc998420007200cc03c07b33996604ca100038406601e03d99ccb3066108000e403300f01ecce659b312840003301980780f66732cd999420142080c803c073339966ccc2500831006401e03d99ccb32265280418203200f01ecce659933094000a401900780f66732cd0994a0001900c803c07b339966ccca500832006201e03d99ccb326450c070a002700f01ecce659b313860224801380780f66722cd991c30102c009c03c07b339966cc0e180814804a01e03d99ccb36627080409402500f01ecce659b323860204801380780f66732cd991c300c18009c03c07b339966ccca180608404e01c03999ccb366670c0106402700f01acce659b332840083101380780e66732cd9994300410809c03c073339966ccce18001c804e01e03d99ccb36625080006602700f01ecce659b332840002701380780f66732cd999c301c18003c03c07b339966ccca580,0x1cb0e001e03d99ccb3662528000e387000f01ecce659b3108600033c3800780f66732cd9894200018e1c003c07b339966cc4a180009f0e001e03d99ccb366250c0518103000f01ecce6599332960284181800780e66732cd9984b0116060c003c07b3319664cca580870306001e03d99cc9326652c0418583000f01ecce659923296020c1c1800780f66732cc9984b0106060c003c07b3399664cca58060c306001e03d99ccb366652c010c383000f01ccce659b3308600036c1800780f66732cd999480001960c003c07b339966ccca500c30106401e03599ccb32665280618083100f01ccce659933286020c241880780e66732cc9194300c1820c403c073339966ccca180218506201e03999ccb366610c0104282100f01ccce659b3338600a2103900780e66730cd989420041881c803c073339966cc4a1000a880e401e03d998cb3442528001c807200f01ecce659811294000a403900780f66732cd0894a0003901c803c07b339966cc4a5008a080e201e03d998cb364210c0114407100f01acce659a21086002a203880780f66632cd108430015081c403c07b3318668c42180,0x20c809c04e03599ccb36645080052404e02701eccc259b223840023202701380f66712cd9914200109013809c07b338966cc8e10001c809c04e03d99ccb3660508030a003302701ecce659b312840105801981380f66732cd981420082500cc09407b339966cc8a100238006604e03d99ccb3066508010e003302701ecce659b312840083001981380f66732cd999420007200cc09c07b33996604ca100032806604e03d99ccb32445080018403302701ecce659923284000a501981380f66732cd099420002d00cc09c07b339966cc0a100013806604e03d99ccb36645080609003102701ecce659b322860300a01881280f66732cd999430106100c409c07b33996648ca18061c30e001e03d99ccb366252c0114587000f01acce659a2129600883c3800780c66732cd9094b00418e1c003c073339966cc4a180208f0e001e03199ccb366250c0102787000f018cce659b3129400803c3800780c66732cd9894b0015161c003c07b331966884a5800a870e001e03d998c3346250c0016587000f01ecce659a21294000a3c3800780f66732cd109430005161c003c07b339966884a580,0x61400e404e03d99ccb36625080241407202501ecce459b31284002a403901380f66632cd089420015101c809c07b331966884a1000a080e404e03d998cb3642508001c807202701ecce659811284000c403901380f66732cc8894201142016809c07b331966c40e10061400b404e03d99ccb3660708010e005a02701ecce659b30284002c402d01380f66632cc881c200146016809c07b331166c40e1000a280b404e03d9988b36407080050405a02701eccc659b203840025202d01380f66712cd981c200072016809c07b339966040e10001c80b404e03d99ccb36605080641005202701ecce459b313840300c02901180f66732cd989c201410814809c073339966cc4e1008a100a404e03d998cb36227080050405202701eccc659b21384000c402901380f66732cc889c200029014809c07b339966cc4e100f80009c04e03d99ccb366470c0602404c02501ecce659b323840185002701380f66732cd981c300909013809407b338966cc8e100416009c04e03d99ccb366070c0209004e02701ecce659b3238600a1202701380d66712cd991c200438013809c07b339966cc0a180,0x1470a004e03d99ccb366230c0550105802701eccc659b303860298082c01380f66732cd981c301450416009c07b3399668c0e1808a0a0b004e03d998cb364070c030a105802701ecce659b303860029282c01380f66612cd901c200145416009c07b331166c80e18003120a404a03d99ccb32227080209104802701ecce659b32386010c480d01080f66732cc899c200418406809407b339966ccca100402a01404a03d99ccb366670c06c0087002701ecce659b312860328043801380f66632cd989430190421c009c07b339166cc4a1808a090e004e03d998cb364250c030a087002701ecce659b31286010c243801280f66732cc909430082c21c009c07b339966cc0a18041490e004a03d99ccb36625080209487002501ecce659b302860101a43801280f66732cd989420015121c009c07b331966884a18003090e004e03d99ccb324250c0006287002701ecce659b31286030c041801380f66732cc999430182420c009c07b339966cc8a180c02906004a03d99ccb366650c0418483002701ecce6599232860083041801380f66732cd9994300410a08409c073339966ccce180,0x29718006603d99ccb30265080009d8c003301ecce6599322840300c41801980f66732cd999420106120c00cc07b33996648ca100849018206603d99cca1266108002820a503301ecce649a130840087002d01980f66732cd981420014101680cc07b331966c80a10003900b406603d99ccb30205080014803203201ecce659a132940320842801380f66722cd989c301540414009c07b331966cc4e180a0860a004e03999ccb366270c04d0185002701e8cc659b31386022a0c2801380f66632cd189c301144614009c07b331166cc4e1808a0b0a004e03d998cb364270c0450185002701eccc659b31386020a1c2801380f66732cd189c300c28614009c07b339966cc4e1804a0b0a004a03d998cb364270c0241585002501ecce459b3138601208c2801380f66722cd989c300845614009407b339966c84e180412b0a004a03d99ccb366070c0203585002501ecce659b313840100ac2801280f66732cd989c300550614009c07b3319668c4e18022870a004e03999ccb346270c0106385002701ccce659b3128600821c2801380e66732cd989c300029614009c07b339966cc4e100,0x8c1218506003d994cb124652c0440b0c283001ecce6199232960202586141800f66732cc9194300982430a0c007b32996248ca5804c0218506003d994cb324652c022890c283001ecce648923296010c286141800f66732cc9194b00019430a0c007b33996648ca5008c2218306003d9948b326612c046050c183001ecca65913309601308860c1800f66522cc9984b0098143060c007b3299644cc25804c0218306003d994cb326612c025810c183001eccc65993309601288860c1800f66622cc9984b00860c3060c007b3399664cc258001ca18306003d99ccb3262128046050c083001ecca6591332960230186041800f66530cc9994b0086043020c007b3399664cca58002901480e403d99ccb34225280050228107101eccc619b3108602b0086001980f66532cc999420138063000cc0793299664cca1008c1318006603d994cb1266508046018c003301ecca65993328400b20c6001980f665328c999420051863000cc07b3389664cca10021c318006603d99ccb3262508001c98c003301ecce659813284000c6c6001980f66732cc8194200060e3000cc07b3399664cc2100,0x12a05430e003d118c3346240c006822a187001ecc8609a31086000a205143800f66732cd1094b0085201ca14007b339966844a50042880e50a003d99ccb34425280054207287001eccc619a31284000a503943800f66732cd089420005201ca1c007b339966844a50000cc0e50e003d99ccb36625080004e07287001ecce659b3128403280019c3800f66632cd989420180600ce1c007b339966cc4a10083100670e003d99ccb32225080409803387001ecce659b30284002a4019c3800f66632cd089420015080ce1c007b3318668c4a10002940670e003d99ccb34225080650003187001eccc659b31286020c2018c3800f66732cc90943012814b020c00793319644cca580550258106003c998c9326652c02a052c083001e4cc6591332960150196041800f26232cc9994b00a804b020c00793319664cca580450a58106003d998c9226652c001c32c083001eccc6598330860005396041800f66632cc9884a0096047020c007b3319264cca580470238106003d99cc9326652c021851c083001ecce649923296002a18e041800f666304c199430007147020c007b33992608ca580,0x28e5050e003d998cb344250c04a0528087001e4cc6593312960250194043800f26232cd9894b010914a021c007b331944cc4a5804a025010e003d998cb366252c0720068007001e8cc659b312960130274043800f46432c99894b00940ba021c007a331866cc4a5800c89d010e003d190ca266252c00642e8087001e8c8611b3128603c0015003800f66632cd1894b01c800a801c007b3319668c4a580d4015410e003c998cb346252c02e00aa087001e4c8659a312960128255043800f66632cd1094b00940aa821c007b3318668c4a5804a015410e003d998cb346252c01a00aa087001e4cc659a312960034155043800f664304d1884b00019aa821c007b3319668c4a100009d5410e003d998cb346250c06a00a8087001e4cc659b312960252054043800f266328d9894b010912a021c007b331944cc4a58080c55010e003d998cb366250c02500a8087001eccc659b31296010a243842800f66732cd1094b0015121c21c007b331966884a5800a850e10e003d998c3346250c0014687087001ecce659a212860003343843800f66732cd9894200013a1c21c007b339966cc4a180,0x42900e522003d99ccb34225280054807299001eccc659a11294002860394c800f66632cd8094a0014181ca64007b331866c84a5000a080e532003d998cb3642528001c807299001ecce659811294000a60394c800f66732cd0094a0003901ca64007b339966cc4a500c30006d22003d99ccb32665200608203699001ecce659b330900300901b4c800f66732cd999480106080da64007b3399664cc2400430806d22003d99ccb32465200214403691001ecce659a23290010a001b48800f66732cd199480006300da64007b33996640ca400030806d32003d99ccb32465200006c03699001ecce659b33290000e4019cc800f66732cc099420006300ce64007b33996640ca10080c6d010e003d198cb366250c0064568087001e8c865133129600321b4043800f464308d9894300150da021c007a3318668c4a18008c6d010e003d19843366250c0042768087001e8cc219b312940250494143800f26632c59094b01202ca0a1c007b311966c84a58080c65050e003d998cb364250c0404b28287001eccc659b212860150094143800f26632cd9094b005404a0a1c007b331966c84a580,0x214a0a801609599ccb36627010103505400b04acce659b313808004a82a00582766732cd981c140850405002c13b3399668cce0a0c05109001609d99ccb36647050602880a00b04acce659b333828084802500582766732cd991c341850005402c13b3399668cce0a0812a04b32003d99ccb366470c0403502599001ecce659b333840200a812cc800f66732cd999c300418c09e640073339966ccca180208604f32003999ccb366670c001a502799001ecce65992138400072813cc800f66732cd989420002d409e64007b339966cc0e100015a04f32003d99ccb3662700000a502799001ecce659b3138400033813cc800f66732cd9994201438403e64007b339966cc4a580409e01f32003d99ccb366670c0201f00f99001ecce659b3339600861807cc800e66732cd998c300039403e64007b339966cc4a50001c601f32003d99ccb366210c0006d00f99001ecce659b33290026804384c800f46632cd9894b0114121c264007b331966c84a5803a010e132003d198cb366252c0014c87099001ecce659a0129602e000394c800f66732cd9894a0114201ca64007b331966c44a500,0x82c001e04e09d99ccb346650c040e000f02704ecce659b312860203000781382766732cd9994301010803809c13b339966ccce180612001e04e09d99ccb366470c0301400f02504acce659b333860085200781382566732cd989c200425003c09c12b339966cc8e180206801e04e09599ccb36667080101400f02704acce659b33386000d200781382766732cc909c20002d003c09c13b339966cc0e100013801e04e09d99ccb366470c0502800b027046cce659b333828209400581382766732cd899c14102a002c09c13b339966cc4e0a080d001604e09d99ccb36665050402800b02704ecce659b333828004a00581382766732cd991c3418c0214002c13b339966cc4e1a0c2110a001609d99ccb362270d0350185000b04eccc659b3138681850c2800582766732cd989c340942614002c13b331966c44e1a042930a001609d99ccb342270d0210985000b04ecce659b113868004ac2800582766732cd981c341850015002c13b3399668c4e0a0aa020a801609d998cb36627050541105400b04ecce459b313828185082a00582766732cd989c140850415002c13b3399668c4e0a0,0x202901404e09599ccb366670d0780024a02704ecce459b3238682c0412501382366722cd991c34140a092809c11b339166cc8e0a0909049404e09d99c8b366470d0482824a02704ec4e459b323828085412501382366722cd981c14022a092809c13b139166cc0e0a0114849404e09d89c8b36607090049424a02704ecce459b323868005412501382766722cd981c140005892809c13b339166cc8e1a023100b404e08d99ccb32207090111805a027046cce659b103840084c02d01382366732cd981c200146016809c13b331166c40e1000a280b404e09d9988b36407090050405a02704eccc659b203848024a02d01382766722cd981c240062016809c13b339966440e120a05009404e08d99ccb36647050442804a02704ecce259b323828021202501382766712cd991c240025012809c13b339966cc8e1a0e12004e04e09d99ccb366470d8301402702504acce659b333868084a01381382566732cd991c34040d009c09c12b339966ccce120202804e04e09599ccb366670d000b402702704ecce659b303848001b01381382766732cd999c241c28003c09c13b339966cc4e180,0x12749004e09d99c8b366430d80037a4802704ecce459b323848000bd2401382766722cd991c341508412009c13b338966cc8e1b0a04a09004e09599ccb366470984c2184802704ec4e259b32386c2290c2401382766612cd991c361109612009c13b338966cc8e130884309004e09d99c4b366470d8402784802704ecce659b32384c1a10c2401382766712cd991c360c24612009c13b339966cc8e1b0284b09004e09599c4b36647098103584802704acce659b3238480812c2401382566732cd991c260025612009c13b339966cc8e1a0012709004e09d99ccb366430d86c0084a02704acce659b323868321042501382566712cd991c34110a212809c12b338966cc8e0a0612109404e09599ccb366470d020a884a02304acce659b303828104c42501182566732cd991c300509212809c12b338966cc8e120205109404e08599ccb3664705000a884a02704acce659b303828000b42501382566732cd991c340442206809c10b339966c4ce120212903404e09599ccb36647090602880a02304acce659b333828100c40501182566732cd999c30040a202809c10b339966ccce0a0,0x212109009c09d99ccb366470c0058423204e04eccc259922284000e011902702766712cc1914200142084813813b330966c48e100084842409c09d99c4b36647080050c07204e04eccc659b002840028203902702766632cd901420007201c813813b339966040a100c0840a809409d99ccb3660705001c005404a04ecce6598303828000b02502502766732cd991c340f20790009c13b339966ccce1b06123c8004e09d99ccb366470d81087e40027048cce659b33186c080bf2001382466732cd999c340401f90009c123339966ccce1b00927c8004e09d99c83366430d800b5e4002704ecce659b3038480059f2001382766732cd980c360027790009c13b339966cc8e180012fc8004e09d99ccb366430d00095e4002704ecce659b3238680049f2001382766732cd990c361009e92009c13b339166cc8e130214b49004e09599c8b3660709808a5a4802704ec4e459b30384c024ad2401382766722cd991c340069692009c13b339166480e130016b49004e09d99c8b3660709000a7a4802704ecce459b30184c0052d2401382766722cd981c260025e92009c13b339166cc861a0,0x104849404e66589c8b3664709000a824a027332cce459b30382800c402d01399966732cc881c241908013809cccb338966cc8e180412009c04e66599ccb366470c00c2404e027332c4e259b323840027002701399966712cd9814300119013809cccb338966cc8a100085809c04e66599c4b36647000042404e027332cce259b323840007202701399966732cd9814200038013809cccb339966cc0a180015009404e66599ccb366070506490027027332cce459b32386c024a01381399966722cd991c340027009c09cccb339966cc8e180009c04e04e66599ccb366670d84d0107000f3328cc659b312960168083800799946632cd9894b0030c01c403cccb038166cc42180039006601e66599ccb30265080014a03300f332cce659a132840002701980799966732cd999420005200c803cccb33996684ca500c94004e01e66599c4b366270c0449002700f332cce459b323860007201380799966732cd9894200013809c03cccb339966ccce18058420d000e66589c4b366462d8006802a007332cce659b332128302142402702766732cd991c301109212013813b338966cc8e100,0x40a005400f99999ccb366662d000a402a007ccccce659b3131480034015003e6666732cd9990941818002c01f333339966ccca5a040a001600f99999ccb366662d0002a00b007ccccce659b3339283028003803e6666732cd9998b60805001c017333339966ccce5a000a800e00f99999ccb366662d00016007007ccccce659b3339680007003803e6666732cd999cb60818403000f333339966ccca592403201800799999ccb366672c90006003003ccccce659b33396c860e0338cc99964722cd998c300117019c664ccb339166ccc4180992004e33266591c8b366470d85821248027312c4e459b32386c241292401399962722cd991c261208492009cccb139166cc8e1b0804e49004e66599c8b366470983821248027312c4e459b32386c145092401399962722cd981c360229492009cccb139166cc0e130015a49004e66599c8b366070180097248027332cce459b321868004e82c01399966732cd981c301308412009cccb138966cc8e1b0f00049404e66599c8b366470d0682024a027332c4e459b3238680c1212501398962722cd991c24022a092809cccb139166cc0e0a0,0xc1c001e01f99999ccb366252c0606000f00fccccce659b332960106100780766666732cd998c300818803c03b333339966ccca180404801e01b99999ccb36667280200600f00cccccce659b3339600072007807e6666732cd9894a00038803c03f333339966cc4218000cc01e01f99999ccb36665080006200f00fccccce659b332860001b007807e6666732cd999ca00007803c03f333339966ccce580d8000d000f99999ccb366462d86420068007ccccce259b32316c1610834003e6662712cd9918b6091841a001f333338966cc885b048420d000f99999c4b366462d820d1068007ccccce659b32316c0032834003e6666732cd9910a60005c1a001f333339966cc8c5a0c30007000f99999ccb326642d82581038007cccccc659933216c11c081c003e66667324c9990b6086440e001f3333399664c885b0430207000f99999ccb326642d820d1038007ccccce659b32216c103881c003e6666732cd9990b60005c0e001f333339966ccc85a0814205000f99999ccb366262d820a1028007ccccce659b31316c1028814003e6666732cd9998b6182800a801f333339966cc4c5a0,0xa8a0e001f999998cb344252c0054307000fcccccc619a31286001a2838007e6666732891094b0005941c003f333339966884a500028e0e001f99999ccb344250c0014507000fccccce659a2129600039838007e6666732cd9890300019c1c003f333339966cc4a10000c60e001f99999ccb366250c0003707000fccccce659b31294021c0818007e66667324c9994b01060c0c003f3333399664cc2580830206001f99999ccb326652c0206103000fccccce659b33296010b0039007e6666732cd1894a0083801c803f333339966cc4a5000a880e401f999998cb3442528001c807200fccccce659811294000a4039007e6666732cd0894a0000d81c803f333339966cc4a500c30006601f99999ccb32665080206003300fccccce659b33284000d8019807e6666732cc981420006180cc03f33333996648c2100030406601f99999ccb3266108000b403300fccccce659b30284020c8018807e6666732cc991430106100c403f33333996648ca18040c006201f99999ccb366650c0018203100fccccce65993308600058018807e6666732cd981430001880c403f333339966ccca180,0xcc01e03799999ccb36665080006400f01bccccce659b332940002700780de6666732cd999c201850001c06f3333399668cce52082a000e03799999ccb3466629040d000701bccccce659b323148203800380de6666732cd9990a41014001c06f333339966cccc520421000e03799999ccb36267290200a00701accccce659b333948002a00380de6666732cd9998a40003801c06f333339966ccce520d8001e001f99999ccb306252c066000f000fccccca65983129601700878007e6626532cc1894b0098843c003f3333289660c4a5804c021e001f999994cb306252c006250f000fccccca25903129400311878007e6666510cc1894b00091c3c003f3333399440c4a180048a1e001f99999cca206252c000670f000fccccce6598312840001b878007e6666732cc1894a0134041c003f332331966cc4a5808e020e001f999990cb366252c0450707000fcccccc619b2129602282838007e6666632cd9094b01140c1c003f333331866cc4a5808a020e001f999998cb366252c0270107000fccccc8659b31296010b0838007e6666732cd1894b0083841c003f333339966cc4a580,0x33004e03799999ccb32247080009402701bccccce659b323848398000d80de6666732cd999ca458c2006c06f333339962c4ce522c29003603799999ccb34267291610801b01bccccce659b133948908500d80d66666732cd899ca40812806c06b333339966ccce120401403603599999ccb36667290030a01b01bccccce658b13394800a500d80de6666732cd099c240042806c06f333339966c4ce520009c03603799999ccb36667090003601b01bccccce659b333948800f00d80de6666732cd999ca00003806c06f333339966ccce520c68001e03799999cca3466728061c000f01bccccce659833394030a000780de6666732cd199ca01058003c06f3333399668cca50080c001e03799999ccb36665280402400d01bccccce659b33394010a400780de6666732cd099ca00850803c06b3333399668cce100421401e03599999ccb36267280210800f01bccccce659b133940102500780d66666732cd999c200802803c06b333339966ccce500038401e03799999ccb30663080016200f01bccccce659a33284000a500780de6666732cd099c200050803c06f3333399668cce100,0xc801eccd99999ccb36665280006200f666ccccce659b332860001b007b3366666732cd999ca00007803d99b333339966ccce5808250016ccd99999ccb36267251406800b666ccccce659b332928a014005b3366666732cd999c94400a802d99b333339966ccce4a0002c016ccd99999ccb366672d140d0007666ccccce659b32316c2028003b3366666732cd9998b60015001d99b333339966cccc5a0002c00eccd99999ccb366672d0000e007666ccccce659b33396c200c001b3366666732cd999cb24001800d99b333339966ccce5b2429011a03799999ccb34267280210808d01bccccce659b133940013104680de66667328d8994200090823406f333339946c4ce10002c411a03799999ccb34265080016008d01bccccce659a132940002704680de6666732cd899c200007823406f333339966c4ce50084a010a03799999cca36266290015008501bccccce659a133148008504280de6666732cd899ca40003821406f333339966c4ce520c30004e03799999ccb32667090218802701bccccce659913384810a401380de6666732cd099c240842009c06f333339966c4ce120,0x3c04eccd99999ccb366670c00016027666ccccce659b333868398000fb3366666732cd999c8010d0007d99b3333399468cce400068803eccd99999cca24467200034201f666ccccce651a33380000e200fb3366666732cc119c800070807d99b3333399660cc600002ac03eccd99999ccb34466000015201f666ccccce659a33300000a300fb3366666732cd119c000051007d99b33333996688ce400028403eccd99999ccb34667000004e01f666ccccce659b333800001f00fb3366666732cd999c8014c2006d99b313339962c4ce5228610036ccd99999ccb16267291414801b666ccccce659a133948a08400db3366666732cd899ca440c2806d99b333339962c4ce5200234036ccd99999ccb36267280010a01b666ccccce659b133948001b00db3366666732cd999ca44003806d99b333339966ccce52083c001eccd99999ccb306252c0416000f666ccccce659a3329602070007b3366666732cd9894b01018003d99b333339966ccca58002c801eccd99999ccb34465280016200f666ccccce659a3328600072007b3366666732cd9894a00019803d99b333339966ccca100,0x3333999666ccccce659b33396cc01fcccb3366666732cd999c80000de66599b333339966ccce522003f332ccd99999ccb366672c0000f999666ccccce659b33396c0003cccb3366666732cd999cb64333199999b333339966ccce5b3026ccccccd99999ccb36467291004e666666ccccce659b33386c001f33333366666732cd999c80000d999999b333339966ccce522003ccccccd99999ccb366672c00016666666ccccce659b333968800733333366666732cd999cb60001999999b333339966ccce5b2013804eccd99999ccb366470c00094027666ccccce659b3238680027013b3366666732cd999c36000d809d99b333339966ccce120],
   14,
   #[0x1600580152054815204d811a043010c043010c043010c043010c043010c040410003900aa02a80aa02a40610110028009800700180040004000,0x2520910236086820c07501d4071819c067018005c017005c014604380f203900d603540ab023c08f023808e023007001c0070003c00f0000000,0x20108041e507241c907241bb06b4191064419105d4167056414b04bc12f04bc121048410303600d802ec0ad0244058016004a00f00200080000,0x2a80a9c2990984242074819c059015205481520510128042810a03f00fc03f00fc03f00ee031007e01f80620150054015002a00a802a0070000,0x17105c415504e012a047011c047011c047010e038c0d503540c602a808e023808e020008001900640158056015805600b002c00000000000000,0x1c706e419d063818d063418d063418d05fc17105c417105c4163058816205501540518146043410d035402c007800e003800e003800e0000000,0x2b309c424608681fe07f81fd07b81e007801e007801c4062817b0578150054014204980fb03ec0c203080b402d00a60260098026008a00e4000,0x1b806e01b806e01b806a819c063818e060018005c817205c816405901560554138046810b03f40ee03b80ee03800d90364091020007100a8000,0x3de0f703ab0ea838c0dbc3520d483520cd83240c202ea09a01e505e413604c410703a80b1028808201b0066019004700e003800a801c0038000,0x24009002400890223088c223088c2150854206081820607a81e007481d206f01bc06dc18c05880f403200ab023806e01b806900e801e003c000,0x27609a0258096022e07d81e807a01da06f41a106841a1060c167055c14904ec13b04b412d04b4103040c10103cc0d70324071011c03800a8000,0x2d50b542b90aac2ab0a7429d0a3c28f09cc265095c249092423b08b420e04000f203540ab027408f023c08f01c80630150054007001c0038000,0x3a60e943a50e903a40e903a40e2035d0c183040ba02cc0a5026a093820b074c1b5066414504300f003c009c026c071018c04700000000000000,0x21f087821008402100840190063818e0638164059015603880e2034c0b702dc08d018c05500e403900ac02a00a802a007001c00700000000000,0x3840d6031c0b682cc0b302b009e024908ec21d086c1cd07341b105d4159052c14b052c0ab0238071018c05500e401d007401d00040000000000,0x28e0a0028009782420898225089421208101e806c01a20650186056c14d05340eb03040940248073019405600e403900e002a003800e0038000,0x5061260498122045a10604080fe83de0e543000c002e90b6c2bf0a8c25d090022408841d406a416505500f203540c7026c062011802a0000000,0x59615a852d14444df122c41910283fc0f483a80d903360cc03040ba01e1069c18b062c17b058014d04fc13103e00dc02c80b2025806c0170000,0x5f1178058f14e451d131c4c7117044e10c83fc0fc03f00fc03bd0ef43af0e4c2e70b902c90ad42a60a982930a1c27607d419c04c807d008c000,0xb802e00b802c08aae2a80a922a0ca8316c857c150453714d04f313844e0132434b0b8020907541720520147046c0ff03740dc024c0850074000,0x5cb172c5c617185c017005b2147c4e113584d6130c48410a0427102c40b102c3b70e6c39a06c01860500132042010803900e203500d400e0000,0x553146848c11f443e10943e40f783870dac28a09f0268093820507c41c3070c1b506d41b506d41a7061416904a00e203400d002380460070000,0x62317945ad15d452b143850012a8471115441d0dec2ad0ab4289092c211080c1cb06b81a0061017f04e812604580ce030c05d00f002c0040000,0x4d913644d9124c469116c45b10ec40c0ff83d30f4c3a60e603980e603170c542dd0928166052811304140b402d00970244074019804a0080000,0x3570d0c33d0cc432d0c7c30d0c303060b802c50aa026f08941db06c41b106c419e05b816004d80ec02f009d023c08a0200046007000e0038000,0x43b0f943d30ed437a0de83490b802b6095c22607601bb060416104dc12603e00b902a80960258087021c0670158044011003600bc0270070000,0x523147c4cd13184b2127c483120c45811243f50ea834c0c282e50b5828e094824208cc205080c1bc065c191059815704e8118021c04e005c000,0x31e0c742fd0bac2d50b542d50b302b90ad425a096424b092c1f7076c1d7066415f054413004080e3030c0c202d00a400b001a004800e0000000,0x23f08c421f087c21808401c4070c1b506b41ad06b01aa067019c067018a062816c04580eb023c02f006c0190064019006401900640130004000,0x275098c253091421807dc1e207841e007101b6065c19705ec15f054414f04b80f403880c602dc07b01c00700164059015004400f001c0070000,0x2c40acc2970a5c29709e027809e0241086c1fc07501af06bc191060c183060c165052414904ec13b03dc0a201c806f011c043010c0130004000,0x4c812a841e10083f40f1c3c70ee42ff0b8c2b60a9828909b424307bc1d3074c1c507141b606d8179057414e04f00e8025004700a801c0000000,0x42c107841d107440f0ff83c80f103bd0e8439d0e0c37f0d443500ccc3320bd02f40b282bc093021a07f81d40670170055011c03c80ac0268000,0x84e208c81120087ec1e847841cd070418b05dc165457514844cf129c49810c04170ecc37c0c1c2ab08181b0062c10902cc08c01bc06100e0000,0x435109c41510543f80f302580958256092024808a820e07c81f207901d5071c1b906e41b906e4189062018205bc104025805900e40260060000,0x61617d85e817a05e7175c5d7175c5d312f049e11d047411984370ff43aa0e7039c0d443300bd02bf0a6c23207bc1df056012e03680a100ac000,0x60818185c9168c53814dc4de12f44a110043690cf43130b6c2b10a8c262090c1ac053c14f050411a04240eb03ac0cf03040a5022404a00b0000,0x53514644e1134c463109c4090fdc3cc0f303920b5c2d70a8828f092c22d08581fa06cc1a30618173059415604d811a04300fe0334099007c000,0x3180c242ee0bb02d70b1422d087821e08001d607581d606e81a4060011a04300fd0310070015005401500540150046011802a004000e0000000,0x4dc13304be12b040a0ce83100af0290088022008481f6076418504fc10703ac0c101b004d00f801e007801e0078010004000e003800e0038000,0x51d143c50f143c4cd11083df0ecc3960de435d0c903160c202c309f426108881e607981ca07281bc06b8198062815104fc0e302a8026005c000,0x48d122c48211d045f11704581124449112443b0e082f40b602a109dc22f084c213084c1bd061413904040d7027c08d01fc04600e002a00a8000,0x27b09b426d09b426d097c24108bc221088420508141e906bc16e05b816805a016204f8113044c10503cc0f303940bf026407d01bc01d0054000,0x96b23cc8e823748dd23748071c806da1590526134047c114844410a036e0cf43290b742b1089413003ec0eb0300070006c00f00300000000000,0x61318145f7176c524145850412b849c10282f40a6828c0a3028b09f024708841e0062c15c055c12d04080ff02ac08d023407d018405900e8000,0x56f15b8527149c527149c527149c50b13f44ef0f902be0af4269076c1b1068c194064415604e811e03980ca03280bc02f00bc01a004c003c000,0x5eb12d048711a442510243ed0f403c20ed036a0d3832f0afc2a30a8c2a309e41f4075c1c505c4155051c131049c11804280e001f406f0114000,0x621153847510f44210ee43950e1c3500ce82fb0b242bb0a98297097c2350894210071419705cc17305b415405101360468048007001c0038000,0x7981e3871c1b906e21b3c6a61a1867b190c624181c5c116cc5b312804680dac3550d5434e074819d063c17004ac11d043c0f1029805f0090000,0x47b1108434105c4080fe83ec0fb03b30e8437c0df037b0de837a0d903560c582e40b7c2d30b042b30ac82b2051812a03c40ce02300530118000,0x54214d050811a843910583de0f3c3cf0ecc3b30ecc3a50e943410adc25008781b3065c128046010803e00da02f80b9019c02c00400000000000,0x41b0f7c3d10f0c3c20f083c20ef03bc0eec3bb0e8c3630d242ec0ad425e07f81ec0688137045410604100f503980ca02f008b018004c00b0000,0x3d40e8437a0ce831e0c7830c0ab029e0a0827409d027409d021e08401e607281ae06481920648192061012004001000310094020c03a0038000,0x417105c4170fec3f20f203ac0e043810a34253087c1ff071419e067819d062c14304cc12e04000f603680cc02e00b802e0070007001c0070000,0x3fa0fe03f00f503c10f043a50e483580d583550d503290b8827e0968220084420307d41f3072418305d0156047811e04000ba02b0073011c000,0x4a91248475119842e10803f60f3029c09c41f1078c1d506d41ae06b81a0068016a05a816a04e0136049c0fc03f00fc03400ae017c02a0070000,0x9c227089b426609982650994265099424b892e24b88ee23808b621548011e1474d1b8467f18581d2074817b05b413604a010c03f80d30074000,0x644163c52613804ce126847e0fd03c60ed83a80e643280b182c60a7023f07d01f407981d80720155049c0fe038c0e3031c0c501f804e0008000,0x8492124825208c7f11bd469b198c65519545f417d05ca17245c7168c595164c585151853414204b212c84b20d7c32b092c1d305c417104ac000,0x72b1c50686196c61f17dc5ba164851e14284640f203680d1c32b0c3c2e70aa427307fc16e045810202c808101cc0720190064007000e0000000,0x7b51ed47b51ed47b51ed47b51ed47b51ea07a81ea05c714b852d142450813cc45e10883fe0e183620cec2cf094821906d817704540a801fc000,0x7081b406c21b0860f183c5b615884fe13344bf123443910e439a0d642da0a1824c088413304cc13304cc13304040bb023c0810194065009c000,0x13d64f1d3c74f1d3644cb132c4c2d2fc4bf12fc4ad92b64a9d2993c5cba30e2c37f0d5432b0bf42e10b4c28d08a41ff07fc1ff05540a501f4000,0x7981a085bb16ac57815dc567150c516139c4cc11083d00f343bc0d982ed0b7c266099825808b81df068015a04fc0c301e003e00c00300050000,0x5fb161c568156052213c44e3126c46510a83d40e003330c9031609d81d206a01a806a017d03840c4030808b021403800e001c003800e0038000,0xb022a98a6e2728986255c92c24048f323cc8e523948d71b2062e1740577153453e135849b124846c10083a70cf428008381b006441200158000,0xa25287ca0f283c8381bac69c1a4466b19a4669160c58315604b011704080cf0267070c171051c14603c40be02f80b0020c07500d40350000000,0x28a0a28287090424107fc1ab06ac1a7069c1a7069c1a7069c1a7069c19905d8167059c167059c16704fc12e04b812e048012002d40560080000,0x180b602d80b4bf11e6479913a44b10aa3d20ebb38bce2f36c4da52c5087c1d4c64e185853d110c4030cfc33f0b9c27905f417d02a00100040000,0x91c53893904c1321d47871d887620ca032803400120048012004801200480120048000],
   #[0xbfd5b4bc2b7287cbdf0ad000e8e7a2b66cfa859f1274c8e4263e7e49cae6ab97c93f602df07a473367d42c00,0x388de2edced86ddcedb557385e11f88de315d0bd8ff8e9979ebbb4aa62f4e9cfa58e52373569cfa0def31b9ddcd52f4dd26f88b339dec377c8c4477410000000000000000000000002d8a,0xa32dc1b274d62fdd5e7736f8a87f1f1dc1a742e70a73ce70a7429d4e8c2eac14bce590d643590e5e74166fced3bae6a9cd5cd274eda64d10f86deb810ce17529,0x558326fce07879df9a82cca18d75f93ae5e7443ee17b85e34782ce4eb979c003111735efcd4a7d00b0a18d3a38d1fbabc9ec79b1b27b74d4214fdf10b8e6e3c5b85ee178f8dcfbce47bb3ec0e5e7ee0fbb9d8979c1,0x698d582698aac134c60b34a7d3a3670bdf5c1668d7da6f4e8e34763bec1182cf385a08fbebeeafb0b7356823506e,0x48031f0a87abaa51f0d5825c18e95e31479b510d44173543cd8f371f3c7ca43250c743250c773554435105cd5510d4413d8cf615104d312ac1,0x11c195febfd6e0d1084b1052e7e3e15be68e6614dec04ec2f791bc66df33791c6bf349ce751a3b686c6bd26f8f87b0193adbd18e65882aae7a77f117dc4a403b7beef9b744047c224eb0000032e3011f095fea1edd52,0x1f1dd093a06baf73b73a3551c2f692add4a5c6296f9f18a504e883005c1c8025fea698dbe20aff5583084aff5b836e0fb556e0d8f87b01,0xe6a91dbdbf608d1e7d373563472df3eee4ae9151694508e945458fb4bc6c145d5126f27bcb6db35175449bc9ef2d0528bd95f67fdb8f70b783de376d9dbbb793de5a011f2adb3b776ac15c4f794847ca05b66b6cc178df61a32ac68e9f4edfbb7ed6f9dbf6eeb4375dcb8c5be60002e5c5a1b2028fb7b9feeb6e0d,0x7e2f5d52886a70dfc97f2400b7cc0ce6c039aaee2a80782ce0b3ccb4082fe0b382cc0ce07389ccb6d911e533abf2c982fd9c4b9aaee28cc0cc8bc047cb6d9dbe623e517b54410777,0x6011cd553fc62755cd51382cee631e6eec3ab0577cd582171e8b2b564f46cf3676b879cbe1b560ea3b24de857a4d82f6b9ab057a182873a14282ec19289da26a1560e20b0599cd5dbedcd5c4160b3,0x1264b9ab26fa96358edd63275d58377cf61b758a99aa4dbc2b020b308d1de1793ac001cd5bbe6913000082ce0b39d2eba700008d1e3470000000002d95251dcc7754dd52e6ae2236ee9513ec35cd57a46544e49bb98d4ffce164a3,0x937cb3d569fd7bdb37b96c9be5227a06f8239ce89156b1d773e79bd4a64ebb7ceea993adcd5b8264ebc4640c42f111bac527583c2f24dc9bf5609275bc2f776ddda6989a62e6ab9aa6989a627354d312e7f0e9bbb45ed72cf0e953345575174557487f6f9c9d786ad04a887aea9bbb64eb926e4df,0x261934c4d631f34079b000f2347cdf22e6eb307d1f34d63442c79b36f182cd5474e8c9c676f173b5381aeb2ba9ed87c00ee97275c9d7275b9ab2758bdb275aef9cbc6ef9,0x4167863f0ea74f5059b1d72ac1443e0b300aadeabd0edf63bf385c7671d9785f1d9785c1f0a19e9b2b8895ee621ec6739804c338ec9beefb586727f7c0faf73b7edc81ca28355e80000000000000000000274b000ab040000038c538751ece65998e532ce027f13fbe3f07fc47059a21e,0x219921990dad6199467596546740ae9e0b310ad1f5866596563bd13b832c4fdd4a60b3a8ad059c166ec2bb7b5d3e28f5d3e2ff560d583bdfe2fe759f17ff48c0389c2595df242772eb670aa9b64eb8664f63,0xc75f1d7c75f1d7c75f1d7c75c02ba7551d3a315d3804333588d58230c70000ae9e0df82cd5474e8ce6ac0934e5815d3a3ebaddeb76852e5e7a4bf0eb0cc836b5111301ba0c0774e9c332887ec4bb58e3afb12ed62dad78c544e78c500f36310be3160b3416e82cc88bee8239aa443e0b7041660114173551f51e6f5bbd6ed0a54505059a2779c2b9aadad514139aafd7c03edca5cd582cdcd582ce199443e0b7,0x9ae6a2b44ec20b3ab0513b449dc3aa3af059806e53b948006a53a94ea526e828fa80015d3e3af9c2f0ebc6380006defa94a171dca7729832d8ed439e0b30000000003d23372963b42b4f85c4063b60b3ab0482cf7410006e1fb9180082cdb87ee46032be0ab05059e3ae00000038c563ae001b7bee56135cd4570cc9059c0ef5d38000000000086641c3aee82c75f1d7c75e1998666ba786669d3dad61991e6c073542f110292b008666d19baf6ac1ab67111,0x41660000000001147451e19900718a32be023ae8e6e3af8ebc332005259482025ac957f48c00000000020b38667b1df48fcbdce16ba7d4a40000d4a7b1d00000866482cd48b81c62a21fa94c33201059d74e01560e3af9c2ea53c3af0ebc62ba950000228a07a46f48c3d23000000000000000000000000000000000f6dc0000009492825012920012920443c2abba084887d583560d222110f000556b55d800000022828a0ecae8a0a283b71ee520ae9c3c7ac5eb4f6a535d28574ead3c,0x5dcd7695dcd769f2ed7735da7db7f89d10f34c570159d5579f8a6b79ab06b4f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bb29bb28000000876e1dd00000006ec20000000000000000000000000000000000000000000007a47e91fa47e91fa47e91fa47e91fa47e9180000000000000000000000001075c1d68a3a28e228e8a3800000000000000023ea000000ab051f50000dd65bad837650dd940000000000000088780000000086641562885c6199ae9f1d7433242e39c2c3339c280000433247d402ba700000219943338ebc332475d1cd08eba39a6f6fc62b1d7,0xeee44cab2f382655979c0b806ee501700dca776b80000000178fde520001dd6800000664f9b68000000000000032ab000032bf7b977faa21f55eda0b55eda0b560ea4bc3aa823a08e825a096823a08e825a096837a0de837a0dda3763be823a08e823a08e823a08e825a096823a08e823a08e823a08e825a096837a0de837a0ddcd573b60af8bdda4b6405ced82be2f7c206703ab067510268b26d1174134c479bf89c03e89fa2c03e89fa2fe27f7e5cd173559015dcc7d1,0x156c802ff50003625000000029fbbfd40d89401c5b80e05c0044820716fc0b8e05f8e300e0b7775e05f7d9e1cdc5ba887c5b81becf05bc39f16fbecf05ae1cdc5bb7d9e0b5c39b8b7701fc16f01e37d902ff5000e154001b49f1c61831fb96060c653f6d894452ec4bb2ccbce559e12f3c0b60012f3800837e0df979ead9a7eea5fdd4c29cf449c25e79954ab3c25e399569fbab669f1205b8285fed924f7f9,0x20538265fedbfd506ff773b12eab7b12c02bba9ec4aff1c06703cc1821aadb757d56f4cb8154c18f755d85770fd8f605d828f7576c4b02ec147b1eec4b831ed2600000837c0000017fa800041960007382001ddc8000000000000000000000000001b128000000000000000000001b12ec4a00081660157fb6ff5106fbfdbae7ee5706dc06703cc182ff6c1bef09f625d96e0df000000a7ec053f623bc0e05d2f380012f3800893aad900000000001c0bef226f761bdfef827772e05c3817e05f8773817,0x12f3a24f4fdecda8a1ec4bb12a02600006c2a87b880ce07917757f55fed2027b1292f3b6250ca69b19957659837e6557fb75cfd8576c9dc3c106fccaa8a1ec7a004bce1fed837c000017fa87fb60cb000000020dfd73f615db2770fbfd75cfd8576c9dc3f5cfd8576c9dc3e0cb7fb60dfdc3e0550106f9b1e85feb06581b128dd577571fedbfd57fa81b12ec4ad8f5fedd897625da4f65900837c00,0x1b4980000080e8203a00003b64ed7001c0b9120ec4a41bf558d43e87f854d7558c1bf80de2161535d56350f93124c4a026808ec4adb241533d4d229e320cb449d01dd8f763dcb0f467d7a4d8941fed0359447c035980550058000d73f61529fbc086989a6ce5e7d8565e7,0x37bbdeef77347c7871701a1bb9908aef7a422a9955443e2dc06fb28f8f1c61c15f0e2995782be1c5c15f0e2e0af871df6401084f097c489c72f097c4880e38f84be2440380de25784fe2ef7dd47c51710010848738271ca16b160c7b49f02fb4f8dc34370ddd2d0cf149953f7a348219eb5880455d49900b56477816ae4dd0d96c0000000211500,0x39c10000000379e5e70415fb0ab625d8969fbd73402b232b450e70605b6c4afdebfda094eb9c1816c40b6ff6e8d241cbaf29e138038b7eed43625dcfc1fed06e8e839400716e550cd4976930db9f72dd894dd1cbfd427e8000014c2800192bc29b084801c3e800112700000001bdf8e05d6d8b817e2940000000001ce08108a80000000845401ce080e706af36c4ab21b7bfc51cdeed12e80e1c4084540,0x979c0b5602d5c9ba00004e2e00649b93b8c8b7257ce4ccb75534e2ab8a4e293ee2fb8bee5e843bdd8203a6d2655e6155eda7db1eebd3b39a0da1534ecb66c4ae7057fa9b1e97fa8fe0b021362536733fdba349b4fe4af5349b1e9b39b5e908388003625,0x199a066680000343d034af69ea0d0f4784e002dc554e4017a4ae7979edf15c87721dc2eb71572198a77fa972191f1c7cb7fadc8783180172192f385c2f70bddebf14865260041d60,0x19dbe88260da615aa192df3145896f981458893d4b7f8f8c1a5771cae66b76ae66b76f84e23e31ddc9643238d8edeb1b47c623ffeee63ff4bce47c60b962d0800000f2e02eeb0001cdca091df4495,0x2eeb5feb775cbcf8a58000013bb06958000000695800000000000000000000657f9ba978bdbe393dae4b2c8d725f84f5d6c0ab237d6120278d00001b498b92c005c72cb9c049ba00e6900009e34329300419c5ab27760676e,0x8f8d273a3e3914e4e75447c7dde477bb5447a8feb36ff5b7cfacd8f8c8fd5fc1776b229c9321e69f86fe21f8fbe44ec4be1bf887e3ef913ce0cbce572c8a724ccbce0e38de13f1c7753f8fbe13f757dd5aa722f5f9cb7faf772a9cc7c63cd8f8e5d7c3bb3f315e69f7671f3dbe7ee58939c939fc37516eeebf31fbb5f72e4e7f72eef5dcffadb011f1fd0fe21f913e62c7c758ba47b914d643,0x4b154db8bc3c025e737bbcafc00126e8f36000657e047c726e8bc34979d2c50b232a810b23b8e479deea7eee6ea78f8e38350fd43f50fd43fc1ffcc750fc03bb98f8e3e3eee5539b7c7bb9025e7090f490f425e790f7c0fe70643d914e499f31d43f8f8e3e7b807b6beebfc7deece5e78fd4245392664dd914edf3b7cedf3b7cedf3b7cfbb9,0xf3b8abe96283f82bfd400af3012f38ed48065bbe138000000016f8dbe25cc2b7c42df106c96df3be942ff5000000657e013dbadf3000cb76df30196eb2bf3293657eca9c16f88000032ddcb75ccf00d92ab170196ee5bb7faac860bfd40bfd4258ae705ad302ff55fea04b15ce0b5a60032dd6b4c65ba036250e704d9281443d8979c101b2500016f88000b92c1753bdd12ea7006f8c0baffba2000000000b986ea7000000b986ea700000677200cb7406773ee88000b985753aff5bbcdb129ce08d2b5cc2ba9cf74402df1000000000f7473b700b8116f89ce09b1282ebe03dd11643f7457fae772000000000000cb740784e000caffdd1a635862c7c60039c1cb744597767de463e3,0x132ab8160e3cf84e9c66ff570249c6576f5db4d67c49d76f5db47d15d1d7455c056ff5d1d7455c056ff00f0547d19877ce3f3966a91f466eff38fce53dcb5dcc5dbe655bb8e691c10fdcb979df13ef1269884bce5fea00055f003b52979d1f1c7ca0000000000979c0004bce0177addea0000d2d000076a44bce0000bfd4962807f072510065ba,0x271fc4e672d1ee88037dfe137893e2f403aedebbfce5f39faedebbfce5f39f7df55a556355a53c54efd3c5784e1edd7455d1576fc18c00000000000000000000000000012f392f3e2361a92359f04373041cfb71edc09c0ac0000f09c0000c51dc093bb930b700eee711b00628f88d800000018318c5d4624a00f09c30fdc2ddc0b001e13981580000000c4971273125c49cc49712731250000000c4957750000000000d630358d831e0c7831e0c607c4ff13fc4ff13fc4ff13fc4fc7b8e6f69ffc52,0x464c0c5c40c5d400238e8e48000000003767dd9f7670deff7c142ef831c2dbb49b7911c0e8527ce075c0ef15a845614d0421309b80429b08ac22b0a68000000010a6a10947c4214d84561158534de448e9e28e10d9b14710c40004533120c29b0a68863bb9c366a21f17bbef803bb9e707bb9e7040006fbe0021370da4f693c18f063da4c03063e0348454842613701c3cf03bb499b39ecb6026550000214d0575a27cc84bee58e6f38be0c6014aa800000a7deff5c18c084546b380150a6e0c6,0x1084d106f3ad62e56d95b256ca31e8aba2928a39df67619d6a75986a8dadb628ed4b820087f61576e0c6103f2e3000003147c5d40000019fde7fa18a3ef7fbe0f02fc0ee353b39ebd38d580006c4a374bd09c00000000000082aa09fb39b72d43f40317500035e70021a3af38dc3c1b39b6e72d621a9870f26d275a2803290d4c3530d4f6254344210984dc000000014c2800000084261370628f8baef7fbe0f02fc0ec2ee2137,0xc1bc00000000000001831ed27d17ccaac5258a4836931f14fc53831b69330639957a2fda4fa2fda4c02655da4e655005ac4e8bf693c44700dbc4499566556d2732ab0639956f250000000e8bf693f856655c18f69379d4f1f28cc0031471a97,0xe8bce8bc3063022cb9a440000000265508b2e2cbe85c26a39a9422991b49c53230630369300001831800132a8007c52544a00f8a78b7e6cf0638a7dc2de8bfa2f99579b38a7fa2f1c2ddf678b7e85fa17df678b7e85fa17df67a171bcdd0bf42fd0bf42fd0bf42fd0bf42eb58f1c7ceff42f831ccabd0bf42fd0bf42fd17ccabd17e0c7591ccab50cab5bb00ecd9e8be655132aa6550e8bf2d70000,0x1d0b800000000000000010cb800c18c0000001831800000002a25003a2fe8bc12f503a1730631d17f45fd0b9cb780995403a2fc18dcd9893a0060c6c18c8044e8bea19030630c18ce8bd831f45f32accaa97ae0c639b8e6e03a1701cb79d0180000a866a2508b2c01c2d03693c18d2f500e85fa2fe6cfa17e6cc1bdec32e2655e8bfbb9e51798b02d63d17fc538319d17f45fd17ba2f6d26e2ddcd9e0c6eb5fa2f099540,0x3063201700060c789c800005ac4000001d178004cab32a80001b49860c603e150000000000000000006d260000132a81f0a8e8bf0630686fa1bccaa01831ecefb3cccaa4cabb1eea83ba0ccab831826550eee40777332aee8332ae0c7b49e0c606d27aaaeca332aee83831ccabaaae0c7aaaea83a31f003c7ed44751295128e38ed2750cd44ada4f063e8be299c18f693,0x6183b49ed264caa1b49d94f32ae0c7831e0c600000c18ecf10000000000000b29c000034370c18c3a2f402b00ba0cf32a860c60000099542d62100b8081ec001831ccab00b951186cea06d920000000,0x6d27b498745fd17ed2750cc53225d8000000000000000000000000000000a29c000000000001d1781ddc932a8003bb902197000000000000000000000021970432e77720004caa7c5200000000995407772000000000000000000000000000000000000000000000000000000a864000002299000000000000000000000003063026559957bb9c51c0004cab32ab9b3c51f913114c89956655736624e8004caa9954012f5a86769300009954def529b4a6d29b4a6d1f347cf76747cd1f3de44eee4995425ea1cd9806d27831ccab831ed270cbbbb9e6cd14cf05bc94c683c39f16fcb7f367c16fc52da4f063e0b7873e2df929e5bf9b300001d17b6934a6f82d47cf929eb5fa2f00b58bbb911439c5b8000e6f78c10000000002655c18f0630000229f0000007773d6b8000000,0x4cab6f780000006d2600000000000000000000000018b5818a3f45e03693da4c28b9000000000c5acc51ccb5c000000000da4f21dc87721dc8779130da4f697da640004a14496c477446cc03fdc3f343d3c3c97457d20781736933bb9eee757de44cda4c000cf9f41100419f481d207bb900000000000051720001ddceafa0432ea54dddcc59600001c3301ddc8da4db4980114c80369300001ddcef2200de44de44000000722601bc8ef77bde9ddcc59626dbd0bf2e600c18ceee4c18f6934db5327,0x26555ac56b15ac56b14cabc72ccabd17ccab32accab14dc5365d1f06399566559955747da4e6559956655995665599570639956655995665599566555d1665599566555d166559956655c18e655995665599566559955649d93b32accab32accaa04bec5ac442acb588132accab831ccab831ccab32accab32ab69308c4cafb6c9399566559956655e39665599566559956a1f9956655347f063c18e655c18f063da4e6559a9460c7831932aa655,0x2e66b8faddab6cae66b8faddab6cae8eba2ae02b7fae8eba2ae02b7f803e27f8a403e27f8a7def27199c6665517699954001b49e0c7b49f45f32af773d17ccaa709d747eee5747fa3fe8f0f797ce9f796655c18e6551f14fc4ff14ce3338cce3338cccab831ccab387991e39b991e00000004ddf354cddf3548002655030634cabddcccaa1f14ca27f13cddf354ccabf14fc4f32a800000004caa99556b15ac78f198765217d12ba5ae0aba5ae0bf13fc4f32af77200000003063000000,0x6d266d26628e1d179d1780000001ddc8000017335c7d6ed5b657335c7d6ed5b640032c3cb3400003e01f8540000cb34007c2a000e1980bcbcc0ac000001797f7725e5fd17ed2601b4980c2dc00026550995400745fb49b0fd132accabb4980608732a80000196b8000004cab83186d2732aed2732a84caa0f8a70939954608332a800006d2732a865ba132a8000c18c7772eee574beee4003e83fa24001c33fa0fe89000000f8a403e29f8a7e29f89fbb9306dbd470635c15733,0x27179c357473e29f667db3f74fde393f7bb9f78e70d01ddc80000271f003693da4c000009b9fd161ddc80003bb96d27966ca1f290cc1730ef773f3abce7f3a5ef1fbcafa27e8b796fe74bdb3f795f35fd16f2dfce77b67ef1be6bfa27cb7c18fa2f990e65ff8a7bb9fa3fe8f60c7e38f96fe73fadbed9fbc7f45fcebddcacdebb4aae6bb4e5ae000000000000000000065d666620000000000000000197599988000000e198000000000628e00000000000000000cbac00026551cdc32cd064780003a2f6b1db6f132a880140191f7978001ddc83866d78cc527c2b7a98000b589966b8f7f0ab866000f854f85400cb37e15,0x271f18a3bbb97773836bbb9eee7bb9198bddccd4b82d800004caa03bb9003bb9c3ce655036933bb9fa0e655cb5c008e900004df61ddca71b9c767230000000004f820000000000000000004f820004caa00009aa413778271900000000000000000995430639954004caa0000000009954eee5354cdde0132abbb94d53377ce33ddc80000000026a909bbfbb9,0x30630009f067c100000099572d7cb5f2d7b2b72c30c5d4321d383c32d7000182b8026551a3e0000cb5f693da4cba3e0db682ccaa04caa0000000cb5c0001ddc809dd4995400a56ef5332d70cb5c060db8378009955815865af96bb06dc1bc0295beee4d1f000cbaf33100cb5f2d73147132a9c8ae3d80032d7cb5f1ddca17693da4f06336933bb936933bb976ff2c3ea4c0ed9ed264caa27c14f7a065afb498032d70099576930000,0xe92badaed7999a800132a80065ae06586196ba7c160c60006d26004caa00c5d7175321dc8743b7e0000196b80b58996bccaa383ddb376cc00265532d70190e868f9837830635ac497d82655000f8572c303914386c5ac4e45386f2c332d70643a000060c60003063c18f0631dbf0000628e00c18c0383c000000383f2ddcb5ced9b149,0x48ec0c18d8588451e030b10675514ce0c766f8123b00000000016b16e1bb86ba2f6754d9acc18e29f28c49e5e8beca7e8bfa2f321de8bf2d7e8bd0d1419e6554d3fa2f27adde9294706376bddafad168b357db4ad9daf76bc19ae76d4995721bc4e43b6a0c51fa1d31470e93badee92badaccd4749dd6f9957693,0x6cffa038004b1850f67f129d34f467bd43f7725ac61094d3e6554e65309593bc15b871724ee5b5cdbf36fc5df17732af5a20421332af77200132a828b3afa402d63b4995a093eb5f4935a0009b612c4467a745e453f3baf45e97d9b49801055413f67300306341b68dd01c164b844b852fb4bd72c3da4f693da4f693da4e655651ddb3,0xa374ccd0148f656d94e83fc213741b4c5d6a1f09f06cadb29c00a97546e950fcf8208a3e109dd74faf3ea75838a3ccf0a28f022994bad50fa0da625358bf232042121ddc81114c213117f45fd17a2858424e8bdd67e8bec934bec49b09f2865619549ed1f1deec49b842633b8a67a8925d6deef8bd008ab62f3421315680,0xcea800ceacd4a67557475d1d7475d1f06367579f94d3d9d58a3e1435ac52f5000df07a07df07a1bda4c12fb25ea37c112fb6f8297aba03e81fa09e85fa1be87665567567c39f2509bc3bf831e0c6c18f0630000451e001d17d922150fcd46019d50000000e8bc0002c93a97430631ac1ef227d7eb0668cc0030b10229930b10da4f107453215d1acc50c41c8a64613e28ddda4f21d,0x3063c18e655000594e0594e008a7c0000000000000995400009954a31b29ec93b29c19d770cc0000000000000001653d94f32ad94e518e0c619d700026550b29c0000b24c0000001653d94f653d926060c618319831801f0a9f0afc2a000001656d94f32a8595b32a8000000004caa00000000000000ccd323cd133334c8f344cccd323cd133334c8f344cccd323c344cccd0c8f0d133334323c344cccd323c1cdc6f91df47371be477d1cdc6f91df47371be477d1cdc6f9077d1cdc1be41df473706f9077d1cdc6f907371be477d1cdc6f91df47371be477d1cdc6f90000077d1cdc6f9077d1cdc1be41df473706f9077d1cdc6f90000000000000000000000000000001656965380594e000132a80000019d58a16b456756285850dd17c50b1479463142c51f5a2a2cb5f6a2cb5a2a2ca8b2d7db831b3aa,0x128bcc2738181831e0c7831e0c7831e0c728bcc2738181ddcca2f3098001773fa267033bb9945e6139c0f0630bc940025170000003693f8a4123fc98b2bdcb83307ca267c83f3587772eee44c2728b8945fa2f7c5334fcdcab37acdeab9aae65ac47c7eee7693e8bf6e7dcb7757da4e655c18f6939456613984651700c447063777332a85e4b810e222da4f063306332d7cb5f2d7cb5f2d7cb5ce5965ae0e45386dd17f45e099540026550060c7d019d178060c64cab6598000026552cb300e8bfa2fe8bc0026550,0x150cca2e07773ddcf773ddcf773ddcf773ddcf773ddcf773745dda2aa3aa8eaa3a8d2a34a8d2ab9879abdf2f772bc96f2536a7ddce247ddcf772590d643590c00eee4eee7bb9eee7bb9eee44caa01ddc836e5c360003bb90eee564303dfd0004e063bb9009c0403017eee70219c0c000000000000013818000000001d17800003693000000000000183180000001b4980000001d17ce078318026555ac528bf773ddcf773ddcf773ddccaf72e0cc12b58ad63ddcf77323fc98b286804c27831ce0728bad62b58f773d17f773ddcf773ddcf773ddcf45ff14ad62b58acdeab9800001d178036939c0e613984e517945e6132517000060c600006d260000745e4e06945f063,0x3e01000000000000cb5cc147063c18c06246f8a4000000183180065af96be5ae000065af96b8000026550000000265500c18c000000995400000cb5c00000183180cb5d6b1000e8bc00da4c0004caa18888003069c446f250000cb5f2d7cb5f2d7cb5f2d73964e5938bce2f00000000000032d765af96b80000000065af96be5af96b800777332a8196be5af96be5ae00132aa8930000000132aaa19a5640065af828e0ce0132af7734498ba36ed30068b99a3ddce02e000000032d7cb5c000000000eee4000000000fa2fe8bfa2c000000007773831ba2fcb5f2d70005ac7bb909956655,0x65ae00000c18c000000000001831800000000000000000000000000000001831800000000000000000003063777200000018348000196b8179280032d700000000000cb5d8348077720007407bb97404000000000000000000000196b818569d0100306900000000000000cb5c0000eee4000000d19334d834be01c48f11100060d3891800000000000000000003bb91f00e222,0xc18f063c18f063c18c00001831a65500183182655a866a13a84d509d4274ff9c338044000f8a400000002a13000000000265f99842011a864000000000265f0c1440000000000018318000000000001831e0c7831e0c7831e0c6000000000001bcc000000000000000003e15f89dc2d000000000e3c532afba3e6af5bbe6afba3d6ef5bbd6ea655e3c79edeb779ede3c66559954995665599566554caac45ac4ab12ac4ab12abbeaefabbeaefaa52a94aa52a94a9c6a71a9c6a71826550473ccab32ae0c7831e0c7831e0c7831e0c64cab32accaa000000000000000000e8bc49d,0x1ddcf45fd17f45fd17f45fd17f772e8bfa2fe8bfa2f00001d17ba2fe8bf8f1e3778f1dffdd17efae0000000001c27709c000000384e384e709dc270000e138e139c27709c00385ae169c2d70b6655622c000000384e384e709dc270000e138e139c27709c00385ae169c2d70b66556754000e138e13800e16a6559955c274cab32ab84e00385a9956655709d32accaae13b85ae16b85ae168000000000e139c27709c0000000e139c27709c000384e384e709dc27001c2d385ae16a6559956655622c0000000e139c27709c000384e384e709dc27001c2d385ae16a65599566556754000384e384e709dc27001c2d385ae16a65599566556b14026554cab32ab6dae16b85ae16ccab8318efa3be8efa39b8e6e39b8df237c8df23be8efa3be8e6e39b8e6e37c8df237c8efa3be8efa39b8e6e39b8df237c8df23be8efa3be8e6e39b8e6e37c8df237c8efa3be8efa6899a266898e6e39b8e6e666999a6668df237c8df2647991f32a991e3be8efa3be9a266899a2639b8e6e39b999a666999a37c8df237c991e647991e6899a26689999a666999a647991e6478efa3be8efa39b8e6e39b8df237c8df23be8efa3be9a266899a2639b8e6e39b999a666999a37c8df237c991e647ccaa6478efa3be8efa6899a266898e6e39b8e6e666999a6668df237c8df2647991e6479a266899a26666999a666991e647991f32accab32accab32accab32accab32a8000001831e0c7831e0c7831ed261b49ed2796be8f7a3ded27008800000fa681b49ed27b49c0220000003e9a1abbfc53f14e0c732ae0c60000200500000000000000002a19a2c400001831ccaa0000e16d42750cd427509d427509d426000000000070b6005a84c00000099840306706cce,0xe8bc0000eee4000000000000000000000000000000000000144181ddc80000000077721d1780000000000000001ddc800000003a2f0000000000eee7a2fe8bfa2fe8bfa2fe8bfbb9e8bc0003bb9eee7bb9eee7a2feee7a2f03bb9eee7bb9eee7bb9eee7bb93bb9eee7bb9eee7bb9eee4145551541ddc8000000003bb9eee7bb9eee7bb9eee7bb90000000e8bfbb90000000000000000745e0000000000000000000000000cb5c000196b8007773ddcf773ddc9ddcf773ddc8001d1780000000003a2f0e8bfa2fe8bce8bfbb9e8bf42103a2f,0x3e026847ddcf773ae89a11f773ddc8000cfd41e750003b47423eee41dbf00007773a118003cea0000745fd179e75003a2feee4eee5ddcbbb9e8bc000079d4000000000000076cc03a2f004f820000000000e8bc00003b67d17cf82e8bc00001a1289f0400e8bfbb9eee72cdeee7bb9e8bc7772c74c7772d23c7772d354003bb9eee7bb9eee7bb9eee74250000000777201d1780000000000000002889a20c004f7b43a8eee7a2f00000000000000000000000e8bc00000000eee7a2fe8bfa2f,0x3a2fe8bfa2f025ea97a9d17ba2fe8bfa2fe8bc01d17f45fd17f45fd17f45fd17f773ddcf773d17ba2fe8bfa2f0000003a2fe8bfa2f000000000000e8bfa2fe8bdd17f45fd17800000000000000002883cfd741f0684ba11ae1beee6e071a12e846b86ee07684ba118b8b5719dc5ab8cda12e846b86fbb9b81da12e846cfd45c5b719e83eb8b6e33000000000028a79fb428839f04000000000000000000000000000cfd4341f0000000019669a0fe58600000013e0e5860000000032c3cb36cfbb3f6cfbb3f401e7b2cfd2cfd00000000000000000000000000000e8bfa2fe8bc0000000000000000067ea00f3a8000000000000000000000077720f809f0500000003cea00002e331dbf0772400000007c05e7500000000d08c0079d40000000000003bb903cea0000000000eee41e7504f839e5e7ea0cf2c0032c300000003425d08cf3ab425d08c768b2dd32d79f072dd0e0fd07c0000eee40000032c3e8bc,0x1ddc80000000000000000000000000000000004c052fb4bd7a2f4c052fb4bd7a2f4c052fb4bd7a2f4c052fb4bd7a2f4c052fb4bd7a2f4c052fb4bd7a2f045c6000045c60000000000000000000000000000000000000000000000000000000000000000001ddc80000000000000000000001d17801d179d17f45fd17f45fd17f45fd17f45fd17f45fd17f45fd17f45fd17f45e00000eee7a2fe8bfa2fe8bfa2fe8bfa2fe8bfa2fe8bfa2fe8bf8f7e8bfa2fe8bfa2fe8bfa2fe8bfa2fe8bfa2fe8bfa2fe8bfa2fe8bdd17ba2f745e000000000000003a2f0000000000000003bb90000000000000000000a20c0000000000000000001ddcf45fd17f45fd17f45fd17800000000001441f45e00745ee8bdd178099fa67fd17f45fd17801ddc8000000000007773d17f45fd17803a2f0001ddc8000745e1d1780001d17f45e3a2fe8bfa2f00,0x1ddcf773ddc8000007773ddcf773ddcf773ddc877721d178e8bdd17800745fd17800032e7000000000000000000000000000000003bb9000d08c0000e8bc000000000000000003423,0xb7cc000000000000016f9800000000000000000000b7cc0000016f99a9700000000000027c327c900013e48013e180009f24009f0c00027c90027c304f92004f866a5c9f2400013e48013e180009f24009f0c00027c90027c304f92004f866a5c9f240000000d4b8013e48013e1800000352e004f92004f866a5d6f98013e48013e1827c90027c3352e009f24009f0c13e48013e19a975be69f240000000000000000000000d4b8027c19f267c39f067c99f0e7c12bce7c99f0e7c12bccd4b800000000000000000004f920004f9200027c902df5eee6df5b7cfbb9b7d6df3eee6df5b7cc17e9326669ec00000000000000000000000177900000005e2c000000179f00000000000000000000000000000000000001a97000000000000000000027c1352e007772eee4007772eee40007772eee477736fadbe7ddcdbeb6f9f7736fadbe60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bb90001ddcf773ddcf772077723bb9eee6df3b7cedf3b7cedf3b7cedf3b7cedf3b7cedf3b7cfbb9eee7bb9b7cc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007773ddcf7736f98000000000000000000000000000000000000000000000000007773ddcf772000000000007773ddcf77200000000000004f83ddcf773ddcf773ddcf773ddcf773ddcf773ddcf773ddcf773ddcf773ddcf773ddcf773ddc9ddcf773ddcf772eee7bb9eee7bb9eee7bb9eee7bb98fe400077727772000eee4eee40003bb93bb900000,0x11f28047ca8f963e5000000000000000000011f28047ca8f963e500eee5ddcf7731f28eee7bb98f97bb98f963e5000000000000000000011f28047ca8f963e500eee5ddcf7731f28eee7bb9eee400000011f28047ca8f963e500eee5ddcf7731f28eee7bb98f97bb98f963e50000eee5ddcf7731f28eee7bb98f97bb98f963e50000000000eee7bb9eee7bb9eee7bb9eee7bb9eee7bb9eee7bb9eee7bb9eee7bb9eee7bb9eee7bb9eee7bb9eee7bb9eee7bb9eee7bb9eee7bb9eee7bb9eee7bb9eee7bb9eee7bb9eee7bb90000000000003bb9eee7bb9eee7bb9eee7bb9eee7bb9eee40000],
   10,
   12,
   #[0x3d03d03a03803603503103002f02d02c02602502502302001e01e01c01701601501301101101000d00b007007002000,0x7e07e07c07a07907707507106f06d06906606406406206005d05c05905805805705605505205104d04a048046044043,0xca0c50c30c10bd0bc0bb0b80b60b60b30b10ae0ad0ac0a90a40a30a109f09c09a09809709509409108d08b087081080,0x10e10c10a1091081051031011000fe0fa0f80f50f40f00ee0ed0ec0eb0ea0e90e50e20dd0da0da0da0d50d30d10cf0cc,0x15a15415315215114f14f14e14a14714514514214013d13b13a13813713413012e12e12a12612412312011d11a115113,0x19d19919419219118f18b18b18a18818418318218118017d17a17917617417217016c16916716616516216216015d15b,0x1ef1ed1e91e61e41e31dd1d91d61d31d31d11cc1c91c61c51c31c11bd1bc1bb1b91b51b11b11af1af1af1ad1ab1a41a2,0x23c23a23923623423022d22d22a22922822522221e21c21b21821621421421221120c20a2062032001fb1fa1f81f61f2,0x27b27a27827527427226e26b26a26726626125f25d25a25825725625325325225124f24c24a24a24924924724224223d,0x2bf2bc2b82b72b52b42b12b02ae2ac2aa2a72a72a32a029c29929829829529429128f28b28828528428328127e27d27d,0x2ff2fe2fa2f62f62f12f02f02ea2e82e62e42e32e02e02df2da2d92d82d52d42d12d02cf2ce2cb2c82c82c72c52c32bf,0x34133e33c33b33833533333333133032c32b32932932732632632532231f31c31a31831431430f30a307306304302301,0x37f37d37a37937537336f36b36836736436035e35d35a35735435435235234f34f34e34d34c34b34b34b34a349347344,0x3cd3cb3c63c53c23c13c03be3bd3bc3b73b63b53af3ac3a93a83a53a33a139c39c39739739338e38d38b389387383383,0x40c40c40b4094054024014003ff3fe3fa3f73f63f53f33f13f03eb3ea3e83e53e43e03df3dd3da3d83d73d33d23cf3ce,0x45a45645144d44944744544243f43e43a43843643142f42c42b42842642542342141f41c41b41a41841641441040e40c,0x4ae4aa4a64a54a14a049f49949749348f48b48848548548348248147d47c47a47a47847547146e46a46546146045e45e,0x4f44f34f24f04ef4ef4eb4e64e44e24e24e14df4df4db4d84d24d14d04cd4cb4ca4c84c74c74c24c04b84b84b74b74b2,0x54153c53a53553553153152f52d52c52c52a52952752652251d51851751651351250c5095065035025014ff4fb4fb4f6,0x57e57e57c57c57c57a57857557156d56c56a56756556556356055e55d55d55c55955855555455355154f54a549545543,0x5b35b15b05af5ad5aa5aa5aa5a95a55a45a35a259f59e59d59d59b59859559459359058e58d58858658658558258157f,0x5fd5fb5f75f55f35f05ed5eb5e85e75e45e15db5da5d75d45d15d05ce5cd5cb5cb5c85c35c05bd5bc5ba5b95b75b55b4,0x64363e63863563363263063062d62962962862662362161f61d61b61961761461360f60d60a6086066036036015ff5ff,0x68768668468368067d67d67a67667467167067066e66e66c66966666266065f65965565465264f64d64a648648647644,0x6c16c06bf6bd6ba6ba6b96b86b76b66b56b56b36b16ad6aa6a96a76a66a26a16a069f69e69b69969669268d68c68b689,0x7067067047006ff6fd6fb6f96f66f36f26f16ef6ed6ea6e96e76e46e16de6dc6d66d56d46d16cf6cd6ca6c96c56c56c2,0x75975875675375074c74874874874774274173e73b73a73973373072d72972672272071e71c71a71871471370f70c707,0x79a79979879679579078d78a78678578178177e77e77d77b77777477277076d76c76976876576476476175f75c75b75b,0x7de7db7d77d37d17ce7ce7cd7cc7c97c77c57c17c17be7bc7ba7ba7b97b57b17b07ad7ad7ab7a87a77a47a279e79e79b,0x82181f81b81a81781481080e80c80c80a8088078048017fe7fd7fb7f97f77f77f67f37f27ef7ec7ea7e87e77e47e37e1,0x87086f86d86b86986886786486285c85a85885384f84e84c84c84984584484284083f83d83883783583383082e827824,0x8af8ae8ad8ad8ab8ab8a78a68a48a18a18a089e89b89789489389088f88e88d88b88a88788788788387f87c87a879875,0x8b3],
   #[0xbc9845a930908dc9fc64e053629b3c825191021333cd678d1b1f151a51207d16d9b709a544754a788ad3e3b34e57e7dd31161c52c245d5c0d040c47ee071b0c7d0fd05c02bd078c1ad5099537f64873e5800e1b5d74f21c1,0x110b8693179a244059f88a9818d9e24150b87a2d505fde8881ae17d0611cac0690fdcd2d1f2eddd8215f3444b295716e623fe4ebf4739b485f54806ecab98f9104846c0b2c7100b0ecd50023411203bf727e0144fa3ab199,0xa720baf73ce6381074456b7d61f3077ab8f11e1f74e2a7cf9bda1baf25119407aad8de6c703bd25624cce6845d584fbb5d315d61a0e8981e5acc423e780a2b082022359b4ac62a26059531d558d8527a4f7f5fedeb3613b0,0x49d2d9e707540423055005581e50804186e1370a3780b896f7c646166863f7d57f3a91fe2a3d2bec9cdf83826ac71426375d088fff869d6b9679e84cba2c9ae901c882004e080126fca348015f1ddc99a133d929e3b84340,0x6d9600d35c395d4b2ed4e92260b49f7d8b71eee482a84e1c14c24be350c76f4702d1ca92a4268a304928a813c619ae1e5de55c932477d34812bd6d594a8d1aeee23199c3131c8805c1d002e3709ec914590dc98801f9b08d,0x8fa0bca18218a0f44df16ab31e0ea66591116908725a57cc5de11897b6152e96484d0668c78940242c79079ee41e6b907981959bc9c737b49ebdfc635c8c6a7e38a19d1dadad2f20147bee81970d52aae355644513b04876,0x2e1758332193c03909659385c4d2790ea7e10dd68412e1c7eb27129c3419a3c1e42e440b4276aa2c6300f64cfd46465a7176695c14d2c7eb19fe873575c9faf576313893d2373e985482e9c352c18b97d456418d1befd87d,0x1096387a479e2d2d38b29de2c925d10cd4fcc2f7c165eea1c4d615835853f5469b98db61384ed4d12f28e188c52292236b21655532738fd0115c7161e9bd261d35511dd316684c4a58440075847694ff001cb34a01e1f7b4,0x57d4955f52257d48513470d3cdf4d916fc220cb217dc669d09116c29e145a4f526189153bb892ab5a9f00617c3c753ca017658e539d161f69569cb03cae812357571ca1d21621a286c3477186618463657682094d5b0d670,0x732047f67f3cf8e89cc5c124d137c60f133ddc418080cf8e85e68522d101ee32d6b55fc814674ee566eb72176eda5562169d457c69a531834de11301d116031a34715a0c739514d6ec9d94b1904f9ffdb9875ee4d0c630dd,0x1a59fa6248f5bd0ea668960ed3e3b91d8e35b798a3b9250cfcaa29245c49ef003ff358ef1b3ef4f85550862721002347113fd5b4f2c58d7f4f97cf3733e2212366b66a190cb7589c711057a3058504c87512b239d405a2d0,0x3293961335d9d8c18280f20a01368c02824d10ac07ca8c1723dd23ede441973044e557ab531bb074b7c6612c34191420581ea4dd02f2d3030e32bb1c77fc25a747633dc4e7812b3cd841cc450778c6b57704fd95bcbc8513,0xba0f1f9029accc06359839981c3d6933159c828488ae91cffa0d3d351076fd6074ec8aadb9135b0c6deef3a0c1c8b6ca846b75f0de75e377c897150d7a58740a806b8d5ab17a2ee2e43d93c0cccb13cb825eb36584bae121,0x495013bb27e8981c56a00d0862c6597bd72c9ca73715eec355f5090eec23b5b4fcd6d3eeb527bf081ca354a95c000a6e567278ba11f7a7168fe8c07858910a84134f9509e3830ff95026e540899411f2ac42b87914ae83c9,0xa6ccd6cc25e3bc153bd30897c7df1912e2c0323b185f5dd176e633e1a952ca4391eb4103317cc718c895e7f71656099d566b80dfb1d2a6481dec7f65778ca116d574c71073fa10d60df9e78882870467955158543eb25816,0x53d30b9f458478e4d7a30260c0d181579eb1f7d5c483878d9a68364579e065b38396c2ba5b0827fd14c0c35fbfc9132e86f8c86785f82a038dbac52f3630bc03f62d4142e1180919da10b1069f8c9835fb88ec8db5aa95c0,0xfb4c64591417147c15e0472b81e8666d4fec859ff07c9c966a9027f31974ba12432d1c3b6c0c1fbd225017131c99eec05bbb016953733923dea0a917c241539cf443c84aff270888156818258576d4d953792bf9c265f66a,0x5c087e7a14e0202c26e669e71a35545dcd89cf766741889a2ece07680cd1d8f26387dee4c97ae37da85cc3181d2154964868242b45a86d16a1ad95777cfa0888624ea09fd3c07e3cd5b85de6e4630c1c68162549fd8aa36d,0xd48e7e053f032cf082e700288d17a70f76d4c4e1716baa4703625acd9dc87a44a23bc785930c21ad5ba378341d0d46ae25015c6f46e173b54de8a718af3cac9f3724e14772a188c0cde1a3876897d58e08137f898ac6747e,0x1a86728416006e0ae997c9bf4131d42c83c4e990b177aacc6df71e23583a05a2b038937ef030dfd9c6c4140ffc4ffe4a006ca99045d50ccb90a4316fb41a0d801610cf8c07924cc2fa073ae2eb6648b94d11af60096a9843,0x88df65af7617c8a63eb2938ad686044da7b50f4798476a1b27d04e4c0016a7d6e21d5a3370552df8ec82f3df0c4ea3076b8f896a9884e820c09f2f6838c5340f22181e1d19316bbbfd7445c42fa49ac3ec80a48da149b67d,0x7d40c7096e7f508453715446e136bb7c8d59769912a173e1270b67c9b50948e417d2220f525e9b3440fa67bc814ee0eb1a149993d1e17bb9988970350e91dbd237645719682d463a80bef5a291cd0499cd708a8171550440,0xa7d4532d7eabf9b42665985491f6e14382194cfa5327db9b3bbc2f8b4c9c14c43cfb9954b13cf04c94d336f93ed78a5105887626c8c58cb6500a598613d5b2e8c3e1439a3bf4877afc60f05070c141bd04553411519f528a,0xebc59c430a89e5fee5147b118ca0ac262e0dbb89052b1d84751b019d2222c333fdd64eba432d2ed00472e8910b58f42d63c0b58eb51591b34f195515b850986801769f57e1642d482dc1a5760623cdaaa976d170dcbfa0f3,0xf8cc9934704d0cb92412aa7c9e75f2799d46041bc686bec55ea70c9af431f4102082216d177be09d9415152d848f6e9a850cc9d89056b5f754e3e5118dbe08c27576dad06e71805a35ec83901450215d3a757c1815dde255,0x5dca7b26098d45d9a0d2b7ae87e56282c615918fe5f3835356a63863dca5cdd8ab9a9698cc8331e0b78424dd2416fd3c55d060edfbb050b9ca9f0585e02442daa40d6d8471927972dca0feb76c11d2d4062405c173622469,0xd8a1cb6e6cf9955f9a786e2610c87a3a3139c30353c5bac38e625ccb5c9d493116f758cffd5b47cceab7d396e98d20890238fd028c673e976131ac45c6f5a29a558ba9d133ab4d706c61d0e0cef29c7d651af65c616b755e,0x5686cfd987354df9a875af72ce76dd360129dbbef844535d6128178c3c19e7329f2748259b6494c91d07f1009d42841e8a88953aa3f214df4291d254f1d475fae13a5989bd837e2bdd85a7d21c2892238e3b6ee4b9b592c3,0x655baf4a5a8f94f2dee0c0d7dccbfd3d8ff4f5ffd3d6ff4d300b8269b17ba1e5d0d5117d2c8069f9a7ac44a583cc6a311d6989e2388828d14c12c981fa3410a0c43000c9ebce6c51b183dd45c9dd033d657de899ca7232f6,0xcc9880bb1fc21621fa2329b19bd0b162e1bc9b85e150f60001515db1715b439895779fb0de65f0a4ab6561b8558054e289064dc5a571b6096066d6696dbd60c5d6190c5d334d6013c4e15b736cb2cac6be4bb41c446fd765,0x3f58a710381c40dad8241f9b07135c1255385257106939d71eb8749b09b9b1a52a82ca0341166a9d7da143eceb0907b12fe5948a0b94c0f28e1e24733f116c65638881c982f815268cd08df48a3ecabcd303de702e673093,0xd01019a84bdbc623fff7113656c36d2b6d2e0f9da49c3546c32b64ad320c0946c0e958634a5e7d2979a861f247dd2efc5c698064966170ea8289f27d67f51d7d31fe6721953a7304290cf356216b218ba87db4b1f049a476,0xb4c5c5bd8a7b41f84b90a5295bfb4b0b277d6f9de21b8e1ae7f501fef95a886363634faee73dcc308152907ddeddc0de759445970e60bee2d42e2a5f4b794809b64eb092e4ab4505a4ad0704a655ce37da084de5dd9d23ab,0xf68885a074a855ba99e6adde9a8f9c18b7e47ab970e09acec59a274a45ed44b6d5f454b9b5499824967f64fdaf4cbc114823c5059ab056a08af37e7a0081c2efa2b9a30be89d0e51a14de4c7fa4e0874733f1cd02eb745cb,0x6f13230e055b3182efd5ef550f8cf0389ae626ba92f7aa8b56331481d4fe27f3da9fcdc6322f91e0805b374487cfb8e039e0a48e700595cbd03ac70bd8f00313a731489a81e3745edc3ec8e35a5bcd63311c3981542aa258,0x7109dce41e56ec6f3681aca79830f223037e1c19339884e146637fca0095b627a64193344a17ac8448f9259c8451ba870300ada88405b73c8fd86d046fa9f3c01791aa936e5544a2ac4550e772e6129e8420f8505712f8a3,0x281b446a800199f2c9c5ddf8cda4a42b51046a90877d60d21fa05dfd28cab830acfec0e6c887e51614f8150d384e6bc87dd389092853cc7082dcea88151cc811c06a07d3c62e2715b86d3e66608114f6e505385132b6d38b,0x7a2093e17204a58dc0e52fdfd2a0af3c806c0f9280038adc49aa6bf97d00fcc3ba97c78dd0095699dfcc733a02c35ad803b7a9fe7ac5783b0c0e8c0bf3121a1f6480464747130494554c3d78a27e0b729c25d7ac24a941de,0xdcce42817746dda1ce2599698d655b6e5e69826215bcac1c94e172338598cf256c7b44ff6c0997705c901130fea0fd898272e0cbb7a54404516eb58a9289f53825cefedbfd517b65adbb67761b3793388d2ec788b3ba0279,0x3348890e814bc19615e5cfaa8b6ac55ad66126e7b32d180a1a1b02af191e8ed11b6cd526cf0c533c2db9a02cc81306c981d3d1031dd1d389074a157f118da90154f9404724a9109d1d4f3dc1dded1f1d0e1334446c4656c6,0xc98ed396105cec06d428018e122ce5333e1cc9111146389de7f0206b95b0480380ce037bb25fdea1c0ea16ca36d5a4324fed78c54b7294ee9751fb51c7ed46caa4d299930f9713875d0d3593bc8b488d937b16a08e80b691,0xf1c738e6e943c7833c198ce4f12d9251745a70545ff158eedcd37b6dc32b186f00e1164a132510427fdf818c7dd6ef1885af96ca1683d875e297720d09d476b3689b24d78931f6bca12a75675e18cdf4301c596026d257d,0x46dcd35f1dffd9808f97a328546b853d9f14ab2c878f75d19ab62856ac803d20d3fd2218a2767cec8d9164d3f3c0d710427ac0ddd8c24a63091cc01824cdf93c76526c97c2693def08e9e744ad5b4cdb995ed618348117c2,0x734515b703a77207bfe77eb49764e22ba7315079f0afb6de860d782f3d9b9f687f014b8d0323dc906e6027c0815554392541948cd5c638805e36456da8522c30289edb4f56d7784a0dd498e2ea7d861a3167a6d925411227,0x6e8183597e54edabaff7071687648170d8098029911fa2a282336f8590f03ad131d155eeec1a66d84f5b60eb94cda3ec2f1f61a498e59dd890689b323db49b66408ac79ffa112fd84d534cc6fc4b57caf507fbc9d0dde874,0x8d989b6961d348a3fc40c674d855ae1ec2c9bdace2c4af43f1ca6e8a2c8dfaf1747b945c72477e6d15b9d7ba17e04b3586388c9aa8e8319d119784193508c3c598b2f39b13b95908747e35432bde9d682c20e871bbf94665,0x6544485497d6cb02400f4bb41efdb215865ea6415ecd84b824d60ab7d56f29405e161a4dd68fa1d3dcdc1965297dceb2aec254212b6dc5c4973867d1e19f43511caa89ce1575289cd353d328e9a816f7c5974e4e946614a,0xdfced776829fc5d79cd2e94c418847756539b37a24cfaa086a6b3ea800f503153e19c03e3b815cd1246be310dc1c61cd5248501e14c3f7410569f937c6bcd9d3013be3d401cb6612a58b1ba2cddcde7f4358709d32619634,0xce45122b62ff1479e5f74efa0a6cbd1a32f45fe74701a205907d6dd0ece567b0abda5237bc88991213ddf13cf283e1b960e7d55f3e46568946805c09da28d54cb1ce420eb67f2b89f9597111c2b14576ac603ac48e14a401,0xc1476a250fea85af5e16667296dbb24aeb0c3d6420a07020d4a02a38145b6a642c0e48488450144a1ef517adbf599ec73c1a80d87297b741dc297a4a38608303f016935f114d25b6e605d0421036828dde72800149c06714,0xa9d75fbd647ed92c3b64ac98d0ed343a480c421b56285e563fb1572bd91147810e722296457efab5b6dff5d8cf9145525ba11d24eb0640e59713dc5c26bd8c321362fa9e8ad86a58d19e75561c089416a46a89916e1993f2,0xa31fb6497b0759659b42fc778b2b22282611e70c56dfbc9a66f22f4ede1816e4c7e75cbe752d1d7cb1a8134e72dafbbd671f5942bd2349ffd7eab031f1ac206a82a08e47d0ce194caa0df4a1439ec39b8807312de2cbb539,0xdec362af428edde405f77ae70f0f214552b07fcac7395bd47a882a5a2dbd560608fd9621884ba055cedaa573c6cd719009c64025e040da36c36c4d512fa445dd8694d8967e904e1d6d190d1420e0c3662681b1e5bf5f1094,0x44807a6786786080afa7f882c48b660f90956e743009be59b08b604ba5239516d7de8d6ca389756cc2b816b450940d1b234df026a1b519788179bb04e2b9cb13a84b9bc0079626530e0e9a94ab1c4a58e622f4a1074ed2c1,0x545a6bb71bf179d1c415755ad18a0e28b838a260e0618380da0e02f4c4a32e704a85e0f39c300404af91f24de00385a75098d858dd074f46150cb51a8061442e65fbb1d2cdbc431a6484ff06ab40d461ff1289ecb659e39c,0xcd9d46c78796506c94273553509b875e43cd4d7225b36d102fb3207ac9d8187547d2887b9c12d400a4098681c38b333b506a1cb096572aa4ca65800871d82ef8e7b807590ba45ca851215f93ac0f911c5f38a778cf3396b1,0x3a99460a4f0c4136229411c8119d8c0d0fe59c9e45f57c5d568744b8ccea4482d71b40b85d77cc118fd451d5a481960a693bf59dab2353761c892466476198b3f2dddcc6906934a2adf18c26f13f504e921f3d8c7c4fd12f,0x6490b89a3e039a165d3037ad40b7f9051fe1120b07d2f85e974c2ef73c8f3e6224e304ab718456f5bdc034f542db8db82643b050a2a8089f8b25e71950404dbf84f3f8cb9dc10ec131c65d255f7a0de53b2bd409c754d4b7,0xf148d7d3710d0d3ad2b246f29b2176632f0c607a1494e01eff5919b8ca272c2490c942a522668f58fd38216c86e03e1b80e82d286b7376d8213a7266ddb57958a267b9480ef85a2d346d41404b0500acde01aa10f2ab86a9,0x551b721208190e129c820e74c48b88af3821e0297ce5954eb57793bfddd7e415e02ca561d0382d5e5796334be9f159e53245879a3d614e3a06b88068c8418e957daabd9dee224bb88920cd31efea01313252874613fc242,0x9807ec2e0f0064f936118e93c37ffc653ccd5be58688f991275d1a74440a6237f0ce97f1e356846cefe691403ad0da4b25f78c3a5454ef47499b4710408597792156ae432e6e07e0f89f31689f4220efd43162a06009989d,0x859be8072cf5dd5e9f2064d55359ee33b2dcc31907e8578812a011eb501b73b5e8ec5516a932c3904f90b41e6d1913315e0c40730e7423fa8b60606a61c568f9f4de8408a6897fdfa100375024ca5c69600edfc51a12122c,0x5053b9d10e71262669687ac5410f6f55980113f980aad001b28d7e93b9d4de165bc30c3a29639e8029a635e1dc42f347004cc15df3722ae0dcba0d3f570ce498c80d4348984c4e33e108b31592f648cad91c6d905d7ae74d,0x6691cfc70d4438f43796e073cd95e54f64752ff094e7584ef80b4d93590d72a1cd0341728743f72decc3868063c9f5a16aa1a9a5dfb540a9c8edca17eeb1de11646acc5935c34094f87b437079c64fe7bc73c7e4ce0b9605,0xebd43eda73ff056a48450e1d4432b20b5fedabdc02577c009bce2ffc206f9bb0332c6193aa796cfd0b70629c0d1f5c471ee13a1589c75ca2cd1082077395bceed6986ed47eeb7a47a992c1c10fd998946a4eca712c7e0848,0x9422b75849fc64fcd16736c513e9cb3dd7e0bd6ca1682960e0cc769d8187c46557e9c7ad412bb7c0674be08bb6d9e2c210abae103646bae21531bf53b504452370ee53c1155b72de19346f21592a569ff04a0038e5cb36b7,0x36c7a4ba1a55b851cba08f1ce00b9b4a48e9b33ee2819b9b1f625fe13926a70314f5430fab72be0181e20502f8cb6e904b8f18ff2d201047e02c27421c5d050bf8883aa1763b3e21a4533a35aeae9e278c45abf99cd6e2a9,0xd9ca1f6a8410f4e66ba0a7d4d1809903225027b9d85c2f1c794338e83c20d7c62a2d54d32248cc24480970b39a0b8a787cd66958b9b34d9085b8e1787a5cfb6233fbc6493cc68587c117b8f052d65af38661a51d978b943e,0xa95249c4439ef5587bd5607d89b3ce46cc086b9980e2bd81b9ce54806d3ff553214980876a4c65bcdbd021fd81844a7058ad65d7d1688df59ce9b81aba76168e1803524218448aa56d6d6ae54adc539962523090cc8fe288,0x17786c5de1aba8419c28cc0f7624955277542c53e07d40a77326867dbe05d7f4166a44b233d25aec0b4a7d6ad84529e4d413b6153]⟩

private def level16 : Level :=
  ⟨3796,
   27,
   #[0xc1040f0006c1cd4060264015049c01808d830010300182000d1035c40805b62000a4291011850a02301820461428087401807a1c000ec7000180e40032c08004dc000081980010912001f060002ac4000507800080d80013118001e83000248600043240004034800e208000,0x82a1bf082837990406ec20a0daa1801b3082834da80069ca080d26a001a2006c32a460060c2480c1810a1830128306019060c0070c15140182921030424286080b10c1014a182025430318005e91280a8043414ce40024810e0419a0207f82180f80a481f204503d029207a,0x9402214650042a850084b50010962802126500424c50084880710962802105600420ac0083ad0010528181dc88283b681807650300ea80641cd004c398d2007340320e480261c9005438e0098719a400e3802a1c50828386c6006fd8840dfb1041bf082837c60286f882a0df,0xa02824ec050498a8809308a11268038249003849084a0920035123802a241005447cd8008fe10811e360023c0d044798a008ec01511c3280237405046a00d08a58a0113801c22560844448c2088d8a0110842422100684418500880a05110680221e650043200d085e01410a,0xa422de04c45bc0928b7c2c016dc5002ce19205980988b2c25015e94802ae207054e5200a8a0851514026290025451300c0a1281413c816026c92804c9248099405112fc82225b80544b7208895602112ac02a25482884a9050895151012a262025445404ab010894a015128,0x8054399001c730b440e616011cc095039810a47301038e602a81cae00437e14a06e82160dc81851b3780033f42106749600cc3600197124232f980065a7800c84b10190401632004c46411208c7408a18b6480306022c5c00078b84c0116f120a2de22845bc4428b7853016f,0xd110415220482a042905214820a0342414061482a2409049340209360040e89048140d0902a08c20474003fa6c007f40c60fe808d1fda8023f044847e09820f8e0841ec820a3bf05047791a00ef02a81de81503ba58047765800ec40a81d441603a350207322140e640a81cc,0x30a43f025087604290ec09421cc4204371c4086e38090de88821a9102435052086a05090d224821a22904340a148680c610d018521ac12042e5c0085db0010b018c216030a42c023485ab0010a2241214411842806308510a4106d70020c42a04188230830054906408520b,0x424246016088c029091804a8230085246006a08c0095118413022c824245902c08b1c04116240a22c0a4245988408ad209115a25022b425045603608ac064115c24822a819045484888a9540113cb082228218444a2208888a0911018c22281184439020882384110648121f,0xc09047f80a08fa09091e410523c816047904848ec24511db50023a680247404a48e824511ce608235c45046b12088d620511aa221235425046a84848d488291a84a8235090c46a0a888d509411a7040233890446684a08cc0c2919f028230e03046184a08c1281118240a230,0x34248c03409180589236310245c26048b8448915210922a403245424248a32109142909228503245084a48a048c914078122c0872440350488068491009492241502438282486122890c0d4121a1282420950484123090a442120c1502418282482122890612812002c8240,0x48064c1024897c21492fe32025ec2604bd848097b08912f242125e48064bc848497b09412ea40a25d42424bb08c096d11812da13025bc2184b28230964c4092cc10c25641444ad82a0955504129042325201464a48430938c80926f01024c4a04498140c9322051232121246,0x8a044d710a09ae205135c12826b82444d69c209a9380935270026a4a424d48d009a9090935048326a014a4d402349a8043935390026881184cf1204996042932a32026546404c9023098d1a0131a24826342904c6848498c241931840b26303424c6028c98d201930840b261,0xa20a4dd44109ba880937510026e9e004dd34109ba202937410526e600e4dc121c9b8243137040726e024a4dc029c9b8053137008726e010c4dd04489b420393680a526d011a4db50209b2894136442826c82504d850249b0245136012a26c024a4d8048c9b0055136008726c,0x11a4ee021c9dc04293bc40327682464ed21809d641413ac12827582444ea101c9d404393ac092274081a4e820489cc205939d0a027290c04e502a09c8241939040b272080e4e520a09c4201938444226f014a4dfc4049bb880137700526ee0024dd54009baa00937530026e,0x90605391c00a6600694cc00c2991e005323300a6461814cd8c0298198053030c0a6338014ba4c0297360052e3c00a5f06014ae003295c9805292300a5200194a243029430605283300a5061814a6430293c81852630c0a4d81814902a828142424f2121c9dc05293b809b277,0xe0a05736400ae382815b14122b6003656d1050ad2209159f1802b2e1805645140ac822915944142b180525604540ac074015804922b065005529210aa7041153c4822a7650054ec140a9d241153d0c02a58908546ca00a8d242151a4142a24e0053c20c0a7b18014e600329c,0x18a057c30c8af860915f04522be086457c1068af820915f008d2be007457c00e4af801995f00322be003657d00a4af750015e62802bc95005792208af241415e40292bc6500578c140af0b4015e14502bcc1805766050aeca6015d94122bbe5005751a00aea00595d30502ba,0xc30458d8208b1b01416344822c6650058c80a4b18b4016362802c5c05058b1208b1788096232802c42a04588140cb1020596206822c295005814a00afe24115fc2822bf810657f00a8afe01495fc00b2bf800e57eca00afd82815f94822bf298057c5140af8a0915f0c522be,0x29045aa5140b5464116a85822d509145aa1068b5400d96a94502d409245a81148b5020d16a04122d400365a83208b4b060168e0282d118245a36400b4140a166c8822ca6c005951408b26081964c0292c98016593001cb24a8116492902c965005918c00b1cb80163e2802c6,0x11a5db5040bb26a017540322ea62805d45300baa6601744c502e863005d000e4ba240917361042e594205cb2048b94b8017294c02e5c5005c18610b8304617060842e0c0505c09210b80b4017014502e0c1805be3048b7e42816e0c502dcc0425b300c8b6501616c16802d5,0x92805f38014be294017c48c02f840525ed4c00bd144217a33002ef66005dac600bb5882176b0c02ed42185da8414bb5046176a0292ed404a5da8034bb500297697002ed2c205da5300bb4a091768e122ed1c205da30c8bb460917686122ed08645da10a8bb420d17684122ed,0x112462faa00c5874018b001b316a2206291210c4e242189402930e268061a01a8c3401d185600530995006129408c264601840452308a50060c1068c1800d9836084305a50060aca00c1420d182c08c304c5005f780a0bef00297da4842fb09245f61068bef00297cd9002f9,0x9208650ca00c9d98019351403218a806431120c858a0190c8843206108640a210c80928190460831f841463f00a8c7d98018fd28031e650063d4300c7586018ee90031c80706389a00c6998018ce7003188068630cc00c6126018c0f003181860630aa00c5d28118b9502317,0xb00867bca00cf201299e70c033a900a675004ccea40a19cf048337889066e1128cde22419b440a33688146691120cce214199c02933331086661128cce224199442833280546658c00cc1c8019818c0330c00665ca410cb8862196f30032cc060658ac00cb148219610c432a,0x61806886a00d0ccc01a1968034329906861320d0c2341a1844a343089068600d8d0c0199a180323430056686005cd0f4801a0e30034192086832014d060189a0c02a3416600682c300d04b801a094c0341c500681004cd019401a016803402890681cc00cfd86019ff0c033e,0x402a6945c00d28b041a5098434a110a6958410d270051a4b300349500a69280c4d2500a9a49904349120a6922114d2440a9a4e300348c0606911820d222051a43300347085468f2410d1a5801a2d600344a6006891820d122051a2410534480626890054d120039a23300344,0x40626a48054d48b401a96005351d5006a1a210d430029a85280350a1806a12300d410129a8168035019806a14a00d3d0429a7d28034e6c0069b1028d320199a6403134c802a699001cd309a01a610c034c66006978c00d2b0181a5460834a8814694cc00d294821a5203434a,0x92806b70520d6e0191ac0cc0357c6006ad80c0d5b0029ab530035688146ad00a8d594821ab288435636006ac6410d58b801ab530035580466aa3300d575801aa6005354a6006a900c8d514421aa208535411886a81068d530029a9c412353404a6a7aa00d4b4421a92032352,0x9906d54c00da63041b4a608369012a6d30320da24029b3260836519806ca1920d962241b25300363a2806c71500d8e2241b1c88435f32086bc4a10d788429af0d4035e0a906bc11a0d7822c1af044a35e08906bc10e8d7821c1af041a35e88906bb0510d74d801ae194035c,0xa1027052014e084829c15280381900a7028054e0440a9c0c80538001686ff2014dfa0289beb28037ca5006f2ca00de54029bcce0037865006f0c300ddf3401bb308237648a06ec3a00dda4029baab0037013086e110a0dbc4621b7a60836e91a06d80168db03441b584c836b,0x90067532208e9e4601d2ca803a495007472300e8e4019d1b2103a2602874540c0e7a0151cf660039c49807399120e6cc601cd180539a003a7351300e5fa001cad280394a050728ca00e40d401c6c00d38c1d007161308e2f0421c52a8038ac206712202ce271401c45280382,0x806478eac00f1d4a01e380b43c7c20878b8014f154a01e2a9043c5509078a9a00f144249e2e1043c25180784a120f050149e0a8483bf801a77c2b00ef04621dd9a803ba91067732300ec29801d7c00d3af6c0075f4a00eb94a01d6a00d3ad40927572300ea94601d548c03a9,0x9147aa0434f540651ea80393d592807a91300f522411ea40a23d480647a90510f260191e4c00d3c9ac007915040f220621e4404d3c8806479100b4f220069e42a803c82d007902308f203411e400b23c8ac0078f4c00f1e9011e3cd003c7928078f1c00f1e0249e3c0433c7,0x21a7b00134f6000e9ec49403d789807af1208f5c4a41eb88c83d709447ae0434f5c0199eb802d3d7ac007ad1a00f5a2601eb06823d6006a7ac00acf5a7401eacd403d599807ab2520f564a01eac8c83d590907ab1a00f560451eac04a3d50d047aa1308f542511ea84923d5,0x14608212c0103cd80207a8a040ac10680e684101cc24203e280406418280280c50070029ffa0513ffa1047f620c4fed4181fc20c13f680167ea3840faa8411f38a303e791407c8a140f913081f252803df08707b60864f6f5001ec69003d89c007b11208f620191ec29043d8,0x80a484d00690990c22130039426d50084b3a01096700212c8a04258c2084b02850947082128e024250c2484a08c9094007a12ea0042491408491049093041a10e0074216140843228106801ca0d48a041940168304145062006a0b4a80415350082822c1051940209b280412,0x918085311410a6209214c052429510885222850a4219214808d429007285338010a246021448504288c2085111410a14502142085428405285032810a0450a1408524280c2485002a50a2700213c8c0427882484f014909f5402134e10426918084d214109a3082134412426,0x1d0085a2a810b40a4a16ea0042c9c0085918410b144221600a542cd5008573a010ae708215c8a042b8c2085702850ae018a1589a042b1142856006d0af0422154e0042a918085482150a9014a15202542a1c2085431410a8429215063042a046485403250a801ca156a00429,0x115086758010ca98021946104328094864c2110c9042a190ca04321148864a2810c46502188aa0431114286222810c3402217c8a042f804a85eaa010bc348217861242f083485fa0110ba450217690042dc20885b38010b6308216c45042d882485b01490b5540216a88442d,0x4d0086e34810dc61821b8928437115086e20e10dc414a1b80a9437e20086dc0110db08221b6005436a24086d00e10da01921b4029436650086c3a010d870121b7004435a14086b002d0d544221a8e10435a14086984110cf002a19c04a433801a866ca010ccb402198aa0433,0x405287744810ea09221d402943a801a874aa010e849821d092143ad00887300c90e6006a1ca80543992408701a410e0046a1c6900437c21286f84150df08221be00d437c00a86f30810de49021bc412437820a86f00c90de014a1bc013437801a86eaa010dd49021ba904437,0x194088c22c11184542230831446105288c1a091180592230033446c10888b2281116308222c4a0445514088a802d1144542228838445043488a006d11645022248284448c208890229111041a2200b24440036889801510d041a21e00543fc10487d01450f645021e208343b,0x8648cf203119b260232e0c046588908cb1031194218a32e0c046489048c91121192205232448446388828c7108518e202a318c4146398248c4a209178260a2d84c245a50428b29105154610a28208544a18608957801127009a2428a0447924088d1841119082a232083446,0x18068e221851c6441238401a470a1808da300d1b7480236490246c82308d8a3011b046123604c146cd4008d768011ad220a3584c146bd4008d432091aa441234e0c046891048d120491a1260234244146810708d020c91a0261234046146808628d120a119c620a338443467,0x6600914c30122928124551404894904913141120f06024140c1482618090410d1209860240628047f31048f1c3011df80623bc0c147711848ec13051da441239484147290228e500c91ca018a39264047249808e412891c8219239490247190068e300c51c5380238a4c0471,0x880692f0c0525d98024bb0c04972a0492e500d25f18024b4803496660092cc301258b8024b14414952980928500d25386024870c048f881891e501523f8c024770c048ee10891d101523a012a47044348e880691acc01234019a46e10848a8c10915102922a181245403148a,0x6c00946d40128c0b0a51c4034a22806944430128998025095024a02e0093f8c0127b01824f440a49e6c0093ccc01279201a4f203149e218293c110d27b18024ee03049d880693bd00127198024e140349c080e939e00126dc8024d060349a080e934180d264221a4cd300497,0xa060984ac012ed86025cab004b6480696c8c052db58025aa5024b5480696a01c52d4029a5ab2804b300669668a052cb00ca58a2814b1414496300c52bd28125780714af888295d100d2b8038a5761184ad6c0095a80c52b4218a5680714ad006695a94092a2980253a4034a7,0x5a009b68a1136d14126da2804db01689b79a0136b14226d62824dac1489b421a136805a26d00744da00ac9b4014d368025a6d48284d780549a5001d34926026922504d244a09a201c934601626840254d040a49a001c9342c1426758284cdc4a09998149330c1426653004c2,0x5c9f600ad3ec013a7da0544f8e00a9e688513b0825276104a4eb95009d5140939241427041244e016409c1d00137d29026fa3204df2a089be411537c59026fa5044de16409bc014937a28126ec1244dd4e009b88c0937118026e0b204dc10d09b9941136f28026de1244db,0x4ea0dca01416860282404c5042580a084309410007a820027503e00aa04430940811a2810036502a180a014105400861280004b50021849fe43093f411a27edc004fc28149f841293f003527e16084fb24189f648293ec82627d8b404fb11c09f608a93ec0a627d806c4fb,0x3500a304b0145ea4028ad0c0515804aa2b4a1144a8622892e00512d800a1f940143f208287cc2050f8064a1f00a943d940287a61050f4424a1e550143f180287621050ec00aa1d0095439109287134050e2288a1d8a0143201a286402550ca280a1141214211092841340508,0x4064a3680c146c8a428d904c51b2094a36412546c82428d8b4051b1540a3610c946c18628d823451b00d4a36012d46c01b28d803351b0056a36009d46c007a8dc50251a8284a35001d46994028d2e0051a4c20a34904946910928d128851a2490a349049466c2028c50c0518,0xd4a6800b94d0013a9a000f534d840a6500a94ca016298528052ca00aa5863014b096029650c052a8608a4c80a9499019292223251c406ca3880c947101828e114851c2182a384129470824a8e104851c1d00a382d0147051828e030a51c0464a3888d146d01b28da03451b,0xa500a6b420d4d674029ace105359c00a6b18414d551829aa8685353d00a6a6b014d4d4029a98c05352580a6a43294d486429a90c25352094a6a41254d482429a8a325350464a6a01a94d401b29a8027535001ea6b4b014d2841a9a2ac053450d0a68a0e14d0d6029a1248534,0x9180a8b21815141152a2ec205445600a8801b15100172a2002e542b800a828c055071802a06208540c00aa8108295001152a0002e5408054a7fb0014fa46029f405453e3410a7c4c014f85a029f421253c1680a7800c94f246029da30453b404aa7401d14ea02a29cd680535,0x8144ac4f001588d082b1448455a8940ab301a954e01c2a9c02e5538054aa6540154c0a52a9c04a5528016aa4f0015496102a9150055200d4aa4b081541280aa86c0054e9500a9d08515386a02a7006a54d8a40a9901b151a01c2a3402e5468058a8d00a95189802a3014c546,0x6420adf12815bb9082b6f00556a8068ad500955a88192b54a805698188ad301315a41192b480c35698188ad1284159e02a2b39052567ec00acdc84159a8282b34a105669090acd01495980692b30033566a060acb28415948192b2ca105648068ac8684158e2412b140a4562,0x3420aee60495dc5092bb88325770464aee02c95dc019abb80325770056aee009d5dc007abbe030576c900aeb12815d60512bab210575d800ae992015d26202ba404a5746420ae852815d31402b9e0055732540ae642915ce8502b840a25708016ae1d2015be2602b7c00b56f,0x3420af262815e4a502bc90a45792144af242855e48502bc8a905791460af228615e45082bc828c5790146af201a95e4019abc802b579001eaf370015e2a402bc4c805788904af1028d5e20512bc40835788016af1001d5e19082bc36105776424aeec8415dcf082bb9e00577,0x944b094a0160a6402c11212582a420b024a096060522c0212257fa420afd05095fa0252bf404957eaa00afb48415f60a22bec04c57d3140af442895e8850abd10a057a2062af440a95e88142bd100b57a1c20af42a815e85482bd0a1857a0514af4d2015e4f402bc9c80579,0xca00b1d80156390612c7648058dc188b1b8015635a402c6a0c258d4094b1a02c9636e002c640a258c4092b1878016330242c5c0a258b6900b1485096290252c5170058a1e00b14d201624b802c4802b5898680b110489621e002c397005872604b0e484961c6902c38d00587,0x4900b3290256652402cc00b25984540b2c082d65b0412cacc805958904b2a80a56578022c942c05918184b230289645e002c8c1425908244b21040d642024ac8400b590800eb207801640b082c813025901900b200b056430242c7c12258f8064b1e950163d2602c7a48858f,0x7060b802905700430ae018215bf10c2b7d98016c53402d89b205b132c0b63d0096b12602d625405a14e00b412121676104acec0c459d4188b3a82916770192ce221259c4422b388841671104ace083859c8244b3582896661082ccc0325998026b32b2016652412cca481599,0xc188bb883117590612eb40a45d4cd00b9d982173b3002e762805cec410b9d3a0173a5502e748a05ce9042b9d1a017393042e720525ce4094b9c6a81738430ae700725ce00e2b9c89217351242e662c05c8c490b9183017230242e460505c73042b8e60c171902c2e1cac05c0,0x8068bed00957d93802fb21445f64184bec8b017d4520afa88615f5c580be783097cc01b2f980275f3c082be2210d7be510af708615ee01c4bdc01c97b90612f5e00c5e88504bd103117a20612f428215e44148bc82885790150af245045e30544bbe218577ac182ee80725dd,0x9410bfb21217f60622fec04c5fd1442bfa0a917f4052afe80725fdc500bf928217f24242fe40c25fccd00bf798017ef1402fdca085fb8490bf703097ee02c2fdc0525fb8094bf622897ec418afd80335fb1442bf500c97e12a02fc22c05f810c2bf003857e11602fb80e25f7,0xc600c03282180602a3008a216010544c0328058037002ffe2845ffc500bff38117fe500affc8845ff9042bff20157fe0522ffa8215ff4540bfe8a097fd0522ffa0a25ff104abfe0a857fc0592ff80a55ff00e4bff8a017fa5042ff48825fe1450bfc0a897f8038aff62805fd,0x4540c162a0982c501b0582a260b0542c16028d82c03cb05803360b004ec17414182a02a3050a0360a1144c158a0182294030450c0608a090c110309820510b04600c60780a8c0f013181c54130388c26071046c0e0a8981202930182a1603b200c05280580a420b0102a2602,0x8504c34c82186982430d42826199060c30684186090930c52106178424c2e684185f90430b600c616a014c2d0a0985982430b20c46164098c2c614185855030b600c61512c0c22614183d904306230460c4604c188511833340305e60660b5d00c16b80982d700305aa8060b,0x424c4f8a01897010b12c2826255042c4a4a0989454131288a26259180c485209893010b11c28262310e0c47808588ba00310d04862181c0c423209886141310301262030a0c402a0988282430fa83061f1504c3e238187c46130fc48461c8508c36c04986f14030d42a061a,0xc500c7f0a818fe14131fb20863f2414c7f0a098dd410b1bd2086365042c6d50218c4470318d20862f5140c5e49218be14131640c462c6810c5780858a6438313c8606279060c4e486989c82d31390586272094c4e412189c50931388706271064c4e0a4989c1193138213627,0x8a08c9f103193e026327c02564f6810c9f8a0993a410b2742a064e8142c9cd801939805327668064cc504c992281932410b2674006486500c91412191a06132343026456410c8a8c099161413223048644a410c850c1190990432130c06424608c84851190882a321628463f,0xc504cb50a0994a06132940586528062ca4d801949904329228265220b0ca42a05948150b2902926520462ca4086994b600328d4086519a00ca314099460a1328c0316516c00ca294099448a132890526512094ca203499476003284c806508904ca10309942018b28540864f,0x80a4cc9014599138033225206644604cc88a81991050b32120a6641a40cc98c0198d150331e2806625500cc58a019868063304821660aa00cbd510197a29032f450265e4a04cbc0b0997812932f02c265d01c4cbb4c0197218132e230265c00e4cb9248196e02632de2a065a,0x4a40cde94119bd190337a30466f4504cde0b099bc029337c50266ea410cdb0c099b6007336b60066d4e00cda8a819b4470336886166d00e4cdb8a099b0027336650066b80a2cd68a099af240335268066a4904cd48a819a8a4133564806694504ccfd001993280332500a664,0xa084ce540299ca430339482167280a4ce49a019caa04338d00a6718a04ce301499c6028b38b4086714e00ce294819c5150338930267101c2ce314099c1340338740066fd200cdf50219be806337c82166f8a08cdf10319be02a337c05166f8098cdf00959bda04337a70066f,0x2e00d3201d1a6401b34c80276992a04d251029a1e0253438072685ca00d089c01a1129034223046842418d083481a11190341804e683c410d0301299ff18033f230467e4604cfc02959fa14133c904c67901c8cef12099d6a0433a45206748a04ce894099d2141339aa80673,0x2504d6c4311ad886135b00cc6b69a00d6b1411ad60a235aa04c6b58504d694a01aca801b5902c26b26500d608131abe28135753006ad804ad598091aaa281352402369faa00d3d00a9a7928234f170069e2680d3c01c9a77200b4e240569c404ad398805a69102b4d202569a,0x804adbd0115b72202b6ca1226d94062db0e401b5c68036983416d3ca00da30095b44051b6880276d140a2da18141b3fa00365d2806cb808ad904289b1602636080276c1e500d81c821b02824360404a6c00146d80009db02101b5e700c6b78098d6e4a09adf90435b50486b6,0xe800dfa0a91be014337c12a06f62504dec4289bd816137b00e26f6c402de78105bc889237970416ee21c0ddc4309bb885137702c26ee9280dd70509bac150b75c02a6e49a00dc6d011b8d282371a40c6e3004edc72141b8a02c37140526e28094dc58031b7d012b6fc0316de,0xd04e1e0b09c3c151387828670f01c4e1e0159c3c161386ce8070c9c00e191a01c3174038600a670c84a4e16a1c1c2c813b85825270b00e4e162185c28039385007170a0d04e100a91c2015138400e470800e4e104381c1885138302c270601c4e0c00d9c1b100b7ff4006fe,0x2640e518c01c9e029393a3047272608e4f4481c8e85039130a0722cd00e438a81c8570039092a07212508e424291c84812b90c3047208540e370319c52142388a04c7110548e220391c44039388f00870fa500e1f4821c3e810b87c82170f4414e1e4a09c3c87038790c270f,0x4540e7c2309cfa40539e621073bc060e768185cecc2439de0a0739a410e726821ce454139cd0147383090e718281cdd03839a22a07304508e608151cc140a397a03472f8640e579411ca8812b95600b729204ae53b001ca328039440527284640e508a11ca0a903941504728,0x8540e970a09d2d4503a524a074a4908e953841d1e7003a3ca107479024e8ee841d1dc243a39a127471424e8e2129d1c40b3a3e0507463014e8d4211d125043a0207074040a2e806829d00d043a0184a7401504e802829d004293a0084a74000b4e800139d0103839fda0873e,0x3090ed20859da7a003b432107682038ed03209da04423b450287668428ec6c301d8e12c3af405875e8016ebcf001d79e003aed48075c81c0eb9002dd71e003ae48a075af800eac0351d588703a9d2107518504ea30849d4640a3a6c05474d1188e9a0a29d364143a6528074b,0x1908ee63209dcc5423b9c814770c420edf2051db810e3b74cc076d9904edb3201db62423b6c0c476d2188edb1281db20703b6348076c3420ed82a09db04623b6088676ccc20ed78851dae4093b5c21276b8026ed6d801dad80a3b58a1476b1424ed62059dad9083b49a10769,0x4424ef02a11de04433bc02527780434ef0014dde22413bbca847768508eed0691dda0523bb404c7765c00eec8849dd85093bb085277604a4eec0169ddb6003bae482775c900eeb820ddd73083ba6212774c026ee82059dd32403b9c0497734d00ee69209dcd1093b99284773,0x4824efc3049df82293bf024a77e00b4efc012ddfb6003bee41077d9028efb0151df57003be2c8077c9104ef52109dea0253bd261077a8a04ef30125de53083bc82527799908ef12211de22423bc404c7788092ef10095de17003bc2c807785108ef09a01de12423bc2482778,0x1188f062151e0c2293c1828c7830514f060351e0c0663c1805a783c900f058601e0a4423c1408c78210a4f041149e08124bc148847818508f039041e0300a3c048147808428f003049e0042a3c008167800434f00012de021093bfec0077ec900efd8211dfa4423bf40c477e,0xb4f110a11e1e1063c3c209787801af0e2a11e1c5413c388c478710a4f0f2211e1a1063c36c10785d800f0b9041e16e003c2cc147859808f0b2051e1602a3c2c05178501a8f0a0169e174803c2420978410a8f081149e100693c26c00783c900f072211e0e1423c1a814783,0x101af1c0331e3802d3c7084a78d0492f1a0165e3440d3c6005a78cc428f178841e2f00a3c5ca1478b9028f170a51e2e10a3c5a20a78b1094f162125e2c1493c5821a78b00b2f16012de2e10a3c5421178ac420f132049e24024bc4c8c47888498f110331e220463c4400d788,0xc04ef29802de51025bca204979430b0f282069e5002dbca005a79400b2f29804de4e5083c9c8127938d20f271841e4e1493c9c2907938426f270849e4e108bc9c2107931094f26012de4d8213c960247916014f222145e44405bc8b002790b800f1e0925e3e1423c7428178e,0x90cf6e0b81edc3413da82a47b5050cf6a0a09ed40723dadc107b2b800f653049eca6083d93c107b268a0f641149ec802b3d904547b108a4f620929ec40273d868067add800f4f7201e9e013bd3bc807a701c8f4b8049e85810bd0a2127a1a042f411211e812423d022847a0,0x544f8e0a19f1c0713e3c0747c380acf870151f0c22a3e184167c30816f872311f0bc003e008e07c00d40f813201ef22703de44a27bc81c4f79e001ee85423dd0a827ba0508f741a09ee42703dc8c827b809c0f701309ee02523dc02c47b80584f70c841edc6413db84a27b7,0xc106fcb801df958603f292c07e520d0fca40e1f9401d3f2802b7e5a060fc900d1f921c03f060057df6060fb90341f658143eca00c7d8c006fa628c9f443383e886527d008acfa00959f422523e58a827c81188f902309f203423e406827c80988f901a09f1c2703e384c27c7,0x2a80fd40529fa80653f500c97ea0116fd5b801fa75003f4aa807e94580fd28701fa41453f4e7007e8c604fd18c01fa11c03f422c07e84184fd08301fa01853f402927e80056fd18c01f9e1843f3a0c07e7c700fcd820df9a009bf321c07e64182fcc48c1f9801d3f300337e6,0x164ff202c5fe68413fc42887f88504ff001c5fe38603fbc0c47f76060fee40c5fdc019bfbc0c87f68184fedc281fd78183fa02097f30036fe200e9fc001cbf8001b7f0c00efdc80c5fb89483f747007eb8600fd6cc01faf6803f565007ea8a10fd500e1fa90e03f520c17ea,0x8f00fff1a01ffe1c03ffc2827ff8502fff0a01ffd8583ffb0707ff2162ffe4249ffc8393ff90317ff2026ffe0689ffc0593ff80b17ff00f2ffe01c5ffc01cbff80337ff0062fff4301ffa1e03ff41c27fe8380ffd0305ffa0603ff30307fec180ff90309ff18183fe10317fc,0x41430218212033002c06228180c440b0188036032980405cf0080b8e010170c3202e182405c30380b86030170c0202e092c05e00c80a61810120392025860404116080806070110c0a01e092403b0c0806252100c41c201814140300e4806ad00fff4e01ffe9403ffd0827ff,0x54302d280a056500c0aae00815540502aa80605516040aa281815438102a830a054150c0ae30081486110290c0a05118440a230281446010288a22051060c0a20c0813c6010230d02046181408c150811828502305060460a0408a284811450302280960440a9408c0a1810,0xc6030438c02085340410a282821c503040828608000dc10238081f828503d014a079140c0f414181c45050398c0206e0a240dc05881b80a90360c8606f14040ce08281981850328a0606700640c40c881880990308a0606206440be284816c50102d821205a05240b2281816,0x824904b0036095282412a500825460904a8a0a0940d14128123825014704bd00209228441245028248255049048a09208541240388248035049003a09128141222818240951048048e090018c1245028238a03047048a08d140411f400822d8010448e0208914141100a3822,0x4d0104e8e0209d14141388a2827094304e02ca09c051c13b5008265a0104c942209928241325028264a0104c56020989c04131290826026304c04aa098092c130123826017104c02aa098039413003a826007304c00d6098019c13001d8268a0b04b1412096280c12c125825,0x80990540c4a0a8092c15005a82a00670558c020a7082414d300829850305304920a6050c14c085829804b0524c420a4190c1482a1829042705201ca0a6091414268082846050508a060a0190c140312828052305002c60a2c08413cc02827980304f208a09e018c13ac02827,0x81c1061028e0c2050c18330083046050608c060c11804181c208300b05060084e0c0019c186c0082f982105f10460bd180417858282e062505ccc020b4191416831182d042705ba0220b210c416401c82c0463058048e0b2108c15812282ba60105543020aa0a241540cc82a,0xa109074ca020e985041d221083a21430750c0a0ce180c19c3008338423067048a0ce019c19b900833062306608660ce600c194c008328823064cc020c818941901238329045062ac020c5380418a301831360106228860c4188c188213831d80106132020c26104184822830,0xa289098c28213085242610a184c204b0998502127028424c14184980a5093010e125850424a0a28494125092451212585042430a0845406108a4a2210c8924218321843a091082c2821041a0c2090a483f204b07e02960ff86041e803383d6141078c2820ec812c1dd28083a,0x14b09e009e13d8d0427223284e416109c81ca139019427201284e224b09c4492138882c2710a584e214309c4216138812c27100584e064309c049613807142700e184e016509c0296138051c27003384e968109b0d421361a0c26c34084d828b09b051213585042680a684d,0x80870b6c61216c9a0c2d924185b228b0b6421616c822c2d814585b014d0b6029616c043c2d800f85b92c10b5058616a0b042d308485a61090b2823216501642cb08485840190b0803215c1a0c2af0c085384910a6894213d039427a07084f058309e039613c053c2780a684f,0x86190c70c1218e180431c10586366010c6c30218c061c31e600862c6110c58822189064431030c86202d10c581221840a6430e140860c0910c1058218186042f830c85fc4210bd2182172031c2e318485c214b0b84096172ca042dd14085ba0830b7190a16e1a042dc24385b,0x928510d250621a4a04430924883128310405622080a8c4100d888200b1104036220002d440005887ec3410fb06121f4058c3e803387d52410f600e21e3029437e01286f40650df804a1bb8a0434b12086960430d3e4021a38904343021868a6010c73c0218e384431c700863,0xf001119a18223341044628a088c304311822a2230410c4600a888cd241117858222f090445a1a088b4149116821222c490c4581b088b026311604a622c090c4580b188b016111602a222b0c24448185889011b112006e224007c44af00887560110e248a21c04dc43cb40886,0x153122007e2478304487020890e001120c2822414c244810e1890214312003a6240070c4800ab8900153120029e240051c4800a1890010f120009e240003c48780088fd04111f608223e430447c82188f904111f008e23dc10447a8a088f014711e021e23e4a0447782088c,0x434112e250625c0e844b815289702a312e052e25c0a4c4b8145897028712e04b625c069c4b80d289782a112d050a25a08944b401689602a312c0506258068c4b00a9896039112a052625406544ac0d8892c341122860a2440f0c4881a389103451220686244074c4880ab891,0x5515c002e2b8003c57400c8ad000715a24362ac08ec55c9a08a99309151870228200fc4ea1e089d01c313a029e274051c4e809b89db4811396102272424c4e484389c9083139011e273c0044d484889a90851342322268424c4d084389a03911340686268064c4d00a9898,0x15716202a62c4051c5880a28b1014316200be2c4013c58801f8b1930916106122c207245840a48b0810916006162c0046c5800858b0004f160006e2c0007c5800078b0836115f03c22be038457c0308af00e515e01c62bc019c5780318af001f15f01a22ba01c45740288ae,0xcccd16466662c8033c59002f8b2004f164007e2c800dc59000f8b20017164001e2c8001c5959808b183c116306822c40f0c5881a18b101d3162038e2c407145880e18b1],
   15,
   #[0x221042208441080200040007400e001b0036006c00c0015f02be057c087810f019c033806700be015c02b8057009e013a027402d8014002000000000000,0x4bf097e12f425d04aa095412a8255047a08f411e8225041a07d40e681ad02ea04ea080c0f181a102e205840b08051008201000200030004000400080000,0x2af055e0abc157827f04fe09fc137825f04ba08f411e823d047a08f411e022c045808601040208041007e00f401e803ac075808a00b4000800100000000,0x246048c08c011802300440088011002200440087c10781df03be077c0ef01dc03b807700e601aa032803d0072005100a200c40088011000200040008000,0x4e10942110420884110822104420084010802100420083e107c20f441e083c107420e701c6038c05b809300c28165017e02fc037004a004800100020000,0x60c0b3813f021183b706ee0dd816b02d605ac0b5816b02d605ac0b5816b02d505880b101308201040207840e881d1038006800c8018001c001800180000,0x34e05dc0ba816c82b8055009e01340268049009200fc01e803b006e00cc0198033006200c401480230042008400e40148029005200940108019001a0000,0x42707ce0f9c1f383e307c60d0416781e3039e073c0df819d033a066c0cd019802e805900aa0134022803d007200e4016402c80410032004400480090000,0x3c307660d8c1a1834306860ccc17982f305c60b4c169829905320a24134826904b008e011c0216042c07d00fa0172028405080910112022403c80500000,0x9f913f227644e489a9135226644c4897912f225644ac88d1103e203c3ff87cf0f7e1e7c3b7875f0e5e1c7c37f86ef0dda1bac3658577006e00400000000,0x99a12d425a84ab06a30ca615b829f052e09fc10e8215042a07d40f681a501ba02f405a80a5012a0234042807500ca00d4019801b0025004800400000000,0x5730ae6158c2a184f3094412482290442086410081c1038206640c8016802d0033806300b601380250046008c00e801b002e005c005800a000c00080000,0xb0115c22b445608ac115622784480082b0e941ae82f385d70b8e14d8293052609ec11d821b038606ec0d1817302840444044008000d000c000800100000,0x12aa219241dc80b8fa7185c2c485810ad2139423cc45908000f801cb030084f309661204238847108a20f3418a02d405600a801300230044008400e40000,0x8fa11d420c03ee07cc0eb61bac37586eb0d7619ec31585db0b7616ac2c5055a0934116820503ca063c0b7816f027e047c07a00d4010d008000c00100000,0x15ac2b1455a8a9c95392a5253e4a6493d927924e24966128b24f649ec91591db213841708261026204c3f987e30f071d4c3a5874b0e761cec26644a78000,0x4d7092e119c2138407080e0f5c1e3836304b408a810d01da03b407680dc81a8035006200bc016802d005a00a401480230042007400c800c001000100000,0x9c612c422803f007ac0e6819ec3358586090c0f581cb035604ea091412282330466088810101d203a006e80d5017a02b2056409c00e8010e021c0130000,0xa3e131424e047c089810e420603fc07d80f701e2032a85df0bbe16fc2d785af0b5e16bc28e84fd08b0102017c0256040c08000f001a0025403600540000,0x9ba13342420453089610641fe83bb86df0c8e189c2b3855707ae0f5c1e3039106780cb017602ec0590095c10301b6026c035805b008200e001400180000,0x65b0b7a1674296852d0a5a14b425e042c08380ff01e603cb07760eac1bd836b06960a6c10581d9030e04dc093811701ae01c8038006e00bc017802f0000,0x840105e2034406880c0ff81ff03f607cc0f181da839d06c80c8419082da054209e41280248045f089e0e581b3026203b605ec09580fb0152010c0000000,0x2fd05fa0970126022c03f807b00ee01dc03b807300de017b02b405640ac8149029204e409481290232046408c811901f2039404a8075008800880080000,0x20003e007800e801cf039e06f80de819c031605e80bd017a02f405680a5014a027404e808c8119023003e007c0082010202040388051006000000000000,0x46208a40f481e0036d067a0bf416e827d04ba097411e820903d2071c0c9817302e605cc0b9817302e605cc0b18152026404c80990022004200040008000,0x6ed0d3619e032b86140a8e13c4256047808ce107c1c7837f06860aec14d828b051609e813c0237044e07940ea81c5034a06840c88171026204400500000,0x5930ae6154c2a185330a24133c23c845908b210641fc83e907d20ee01d3839706ee0d5c19b832306260c4c18182f30566098c0f0816f0232025c0010000,0x5a60b4416002c00580093e0fbc1dd83ba07720de41b2834506480c90192032406080a80128020e037206600b40148024e02cc040008000a000c00100000,0x5150a0a141428285040922113020d840b08160eec1cd836b06b60d6c19d833b06560c2c13d823a0452085c0fb81d6038a06d40ba817502e602c80000000,0x3ed07d60fac1eb83b7076e0e9c1cb8396068c0d181930306060a0bd416a82d505a20ac0150023f03dc07280bc0157026c02580120011000000000000000,0x29804d0092011c0236042c08540fa81f503ea07940f281e503ca07940d881af035e06bc08780ff01fa037406e80cb0196031c05180a2000200040008000,0x3b506ea0d941aa834406280c1017a02d40548098c131821d03f804e809d011a0234046808d011a0234042806d00ca017402e805d00ba004600880090000,0x45c07b40f281d503aa068e0b9c14b8277044e06900d181930286040c08180c30166028c049809300e601cc0290042004400480010002000400040000000,0x73e0db61b2c355861b0c16172c2bd856b0a3613ec24d045a085410241f48378064a0c9418202d3056609cc139821303c406700a48149025203500498000,0x83e101c1f383b7072c0d8c194032006400c4017c02f005a00af8145c25f84bf097e11bc1f58386060609b00fd819302a40344050808100a200c40108000,0x3b007580ea41d48399061209a41348249049208a41128225044a07940ea81b5036a06d40d901b2036406880d081900320060008f00ec015201500080000,0x915120a225442287750c46153c266848a089410681d30356067c0af812f021e03dc05b80448059008e011c01b80370066008c0088001000000000000000,0x6af0c7a18242d285610aa0148028e04dc08f811b020b03de075c0da81b50356060c0c18163028605040908119022203e407480a000f0016002400100000,0x7be0f7a1eb43ae873d0e7a1cf438686bd0b9a14f427684bd08fa117421e840d079a0cb41558289044808880d9018202e005800a80120024003400180000,0x70a0d541a28335064a0bf416682c5054a0994126021b03e5070a0e141ba831405880b0814f027e04e4098812101fe03b406600ac00f4019c01c00180000,0x6d00c7a18342de855d0a3a133422e842b07d60fac1e583bb07140d2818c82e8058e099c112822503a806c80d800d001a002c0048007000e001800280000,0xaf41588294850909d213042488481090211e423884590882110421b8425080a0d3c17782b504ca086c10981f3036205e808900cd0168022002400280000,0x4a0092012002380460088010e0214040808100e5c18b82e705ae0a5c143828704fe08fc0f781ef031605ec08500fa018402080210042008401080110000,0x4e708ee115c21b843707ce0f1c1ab8347066e0c5c18382f7058e0a5c12b8247040e081c10381f703ee079c0cb8197030e05dc0b3816501c801c00100000,0x7300e601c4036806b00c9e17ec2e585bb0b1615602ac04b808f010181fd03b206bc0cf818f02de05500a20132024c043007500d2012400a001000080000,0x6ea0db41aa434486890cce191c30385a70b4e165c2b385670ace14541ec83c907920f241d4833906120a24114820d039a06740c28165026a04c007a0000,0xa2212e4250847d074a0e141a2833b06350c2216f02ce054c0a36135825a0401075a0e74138813101e002c00380060006000800100020002000000000000,0x667094e119c23384220840103c1dd038a06940c2817d02da05940958123022203c406840c0817102420400060009000c00180030006000c001800200000,0x94a129425284a508d411a8231035806900ce0190030806100c20180018f830f05fc0bb817702ee05bc0b7816d01700240040007800e0018002800480000,0x7bb0f761e203ba07640ec81b283260547094a12942528475088a11142128415082a101420283e5076a0ed41ba831505ea0bd415a81ee02b202400000000,0x324061c08f0110021003c007800e801c0038007000cf018e02fc05f80bf017e02fc05380a7014e029c05380a7014e025c04b8097012e023c02980330000,0x51409e8139026104c2098412c8250848107720ee41c4835906900c3818702ee05dc0bb817702ee051c093411301e6032c05980930076008800cc0198000,0x2bf055e0ab4136824d048e089010a021303a6070c0d9818302e605800a7012e023a047408680fd01d4035c06b00c6018c029003a0054008000400080000,0x5cc0b5816702ce051b099012a02440468088a0f941ea83a106bc0cf817602dc057809240ec81b9037205e40a4811701aa0290041007200c001800180000,0x75d0e581bb034e065c0bf6166c2a5851b0a36146c28584cb099612ac2538457080e0f1c1db838706ce0c1416282a503c406c80b90162022002580180000,0x11b322a6440881f8fc71f0a3d0c7690e2e1b2434846688c7017c02c9857b0a9613cc27184db094411b820dc3d3874e0ddc15f428384a6088c04580500000,0x39d06ce0d0c1a18253045a08b4116822d043a087410b820403a007000e001b0036003bc07600ec01d803b006e00dc019802f005c80b9015202a40548000,0x45908b21144220843108620f241dc8379066e0cdc19b82e605880ad0112021403e6067c0cf817f02fa05f40be815d02ba03540628061006200000000000,0x6230b821704270844008600fc01b8036006a00c80180030005c00b00150029003e005800b001200200038007000b0014002400400040006000000000000,0x9bc11fa2334426879b0e961a2c2f405d609b60d38145028a051409e812d0226040c08080e901b202fc05b80a501300240048007800e0018001400200000,0xf8c1e8e3cdc77b8e771c2e371c6e38d77196231446100c1017402d8057a0a4c131025e04ac08f8117020043f087610e021a6c32583ae053e09440700000,0x7e40fc81f103da07a40f181d703ae075c0e0a1bd436286c50d0a193831f061e0bbc15f8297050e09bc12b824f041806220a8011601e803b005080778000,0x41107360da81ab82c404e808b80f501c9032805d00ba01530296052c0a5812b018a031405a80b5014a01c0030006000c001800300040008000000000000,0x38006e00d901aa035406680c5018202f405e40ba816b02d605ac0b5814c02740466084c0f181c30282037c055807b00b6016c01c8029004c009800a0000,0x98d0ada14b428684fd09fa11f01fe03bc07380cb018602ec05b80ab014d829b05360a6c0dd81ab0356066c0bd813b02760280050005f009600ac0048000,0xa18135026204bc0978124e22d842b08260fec1f583c107720ea41d0832005ee0adc11a01d40348053007200c40103016402880510072008401080210000,0x4ab08d610a820483c306e60ccc191831305c209c00f801e0038006c0090010001c002c005800b0016002c00580090010002000380070008001000000000,0x8f011802240440083e0fd61fac3e186df0dbe1b7c36786bf0c9416602b405480a4013c0238040006c00c381548226042c08180c900c0014002400080000,0x8e4118822104200830101c1ef83a606b40ca81740298053009e0134025004a0088010301f603cc07580db018602a8046807500da0194028803900080000,0x8080ef01d2037406c80d7018a030b857d07780e301b2036406080bd015a02a404e8091011a0224042007b00e601bc02b8042807500ba0114016801d0000,0x1257248e48fc91892312462484490011df237c45f885990b32126420482b905520823fc47f80ff01fe03ec07c80f901f203d804b4031803b205140488000,0x36906ce0cc016002b005200a001280240042008000f801f0038007000a90142028405080a101220204040808100b2016402c805100a2014402480208000,0x71a0dd01a5c33b86510c82190431386050c0a17942f285c50b6616882d105a20b04158827c04a808560e5015101ef035606280b40134022002400300000,0x4fe09dc137825f048d08ba10341ee837d06fa0cf419a82d404f609ac1298223040407c80e901c2038006800af813f025604a807480c7018c02900520000,0x75d0e5a1bb436506720c7417682ad051909ee131c24a8485086210041f883b106fa0cac165827903b206e40dc81b9033006600bc012801ec01d40208000,0x36506660cb018602dc05980a3011d022a0454086810401f803f007200dc0198032805080a0012f023e03fc06f00ce015c02a803c007800ec01c80180000,0x4c8092e11dc2238427078e0d541aa8345068a0d1417282a5050a0914122823103fa06f40ce816d02ba0528085010a01f403a407480e9019002200120000,0x7190d8a1ad42ea85950aa41348261049208de0fb41d6839d06f60da416c82d905720ae41348249049208e410c01d7034c06540aa00f4014801440208000,0x18f031c06380bf014e029c05340a6813d021603ec07580eb015402a804d009a011401e8035006900b0016002c0042008400c80190022004400880010000,0x1ca039207240e481b9035006a00d4019802d005a00a40138027004a00940128022c038807100c10162023003e007b00f001e00338056004a00900090000,0x5380a6e14d8291051e0a1c13f827f04fe09d4136426c04d709ae12dc21183f207c40f481e103b206000a401400230044007000e00118022c03980100000,0x35c06b00ca018c031806300c2017402e805d00ba017402840508095012a0234044808500fa019402e8058c0a9815302220384058808100a000800000000,0xc0417e82ed05b20b54166828884e909b2124422483f907a20bd80ff01e603ac07180df0156029c049808b00f601ac01f803b006300a6010c00180030000,0x99a12f425a84a4093812502460484090810621e683c5078a0f141d68395071a0e341ba835c86790b9016a023403f407080c980b9010001c002000180000,0x5740ac815502a204fc08d80ff01ec838906d20ca4194830905d20b6416c8299047208a410c81e903d206d80db00e601cc0318053008200c401040180000,0x1087210e421c82b905720ae3c587830e961c8c35106070b88159025e049408e81130212040206730ba615ec2ac8481081c0ea818002ac047807700b60000,0x43108220fc41e383b5076a0ed41d283a506ea0dcc189830305460a081188221042206840b88151016002400400080010001800180030006000c00180000,0x77f0efe1d3c39f871f0dde1afc34f85cf0a58131025a048308e6114c2198433079e0efc1df83af056206d80d3017602dc053809a00f4018801900110000,0x8d810d020e040c07cc0e941ca839506870cae165c2ab849708ae101c1e383b706ce0bdc16b82a704ee08140f081af02380470051008000a001000080000,0x7eb0ef61dac39586ac0c7016e02b405480a50132024c0488088810501d2033406480c1017202d4043806a40b4810c015001500280040000000000000000,0xc5018202ef45aa8b1515aa2a9453a89d31346254c479086210241fc83d907820ec41b08331061a0b44150827904d20924094811901d202e403080280000,0xb9216e42bb852b0a1a13b826ac4a3093610ac20d83db072b0d961a6c30d854209e41308251047208840e401ac033006000b4011001da033403180180000,0xce7198e325c4cf892f117e1f3c3d3874b0dce1a94317852509da11301fd83cf06de0dbc19f03060544080810101e2036406080c10142014401400100000,0x1c5c1b8c2db857b8ac612be257c3f087810e5a190031005f00b06150c20c0378062e0b1c12b81c7034e05040a081210222040407880f101c003400300000,0x85310a6214c429885310a6214c429885310a61e8839906b20ba41608281047208441048209031105e20b84130821103020584038005e000000000000000,0x90511ca235445a87ab0bb213dc2038397072e0c9c15282a504ea08cc0e98133016400c00180030004000800100020004000800100010000000000000000,0x11d422dc3cc07880ef01de03b407600eb01d603a807480e801be037006c80d901ae02a40400057006c006400c801600260048007000a0010001800080000,0x55b0a96152c2a5854b0a5613ac25984b30946124c24183ef060c0a80150029004800900118023004600880110021003800340040008000e001800080000,0xaab149628ec50d8a0b13b6276c47508da115421e842d085a10b41e6433c06780c30186030c05f8045008600f401e803d007a00840090012000400000000,0xd9e15aa290c4ec898e12b4246844906830c06178c2a984f309c612cc247843307e60e4c19c029c04f808300eb819402e00480088009000c001800100000,0xa85150a29d45328a6514ca28944b288f9116e1fe03d906b50c6a181428504fa099412a8235046a08d411a8235041207c40f481e1039201b401b80080000,0x5b70b0e151c28b84f709ee135c1fb83f706ce0c9c19382f7056e0a5812b025604ac08d80eb01d6028405080a101220244038807100b200a001000000000,0x85a0f341aa433486650be8179025204a409281250232044408880e681c4032806500c6013c0268045008a00f401e8035e06bc0c780be007400580030000,0x6b20d64190032006400c6017c02f805b00adc157825d049607e60f041d8834106820c4418882a105420a84148827104a20904120822102c202400180000,0x9dd121a23743f687dd0fba1f343e6878e0db81a7c32985dd0b1a14d42588459088c0f541da038306360a7c12f020c03d0064c090810101ba02b402a8000,0x8110fae1f5c3da076f0d7a1834306851b09f612a424c84790872109c20383f707ce0ee81d4027804f0092011c01e8037005e00a2012c016802800280000,0x9fc1316231044a08140ee81c0037806e00da01a38336860d0bfa15f42b6856d0a7a126423c8399072e0d941aa8315062a0ad414a8295039c06480a10000,0xcb31946324c6318c6318c62f0c5998b1315c627ac49907920ebc1c98347066e0c34156829d052a09d411e818d02da05140a2812d022a026403880330000,0x51d092e121c23b847708ee10781f103e207640e881c9039207240e081a9032206240c4818902e205a40a481310242048408c807080c1010001c00380000,0xbdc17182cb04fc0980127c2298447087e10281f003de074c0df81b1031906220b2215342828464084c0e9819682d804b007500b10102010001800100000,0xe2e1bfc375466b8c4f168c2c9856709ee12dc1ff837f06de0bfc16f829f052e0a5c14b829704ae095c12b81cf02ed057a09740e48179029001580100000,0xb2a14e428c05180a20142028004f809c011902208431086210c41f483e907d20fa41f483d107920f041d4834f03cc0534092810501fa03d404d80930000,0x8800fa01ec03c806000ac0144027804f009e0138027004e007200e001b8037006c00d801a18343062e0c5c16902ac051808b00be017c02f803300100000,0xca619082d505720ad414c8295050a0a0410f41da836506ba0d341a68335065a0c7418a830d05fa0b3416282620484090810d01ba02a0048004c00780000,0x1aa3351062c0b0815602aa04b0064189db12d6224c3e185630aa011f020603ec07780ef01de03bc07580df01a602bc05780a300e6013c0258047008e0000,0x16c52c0a5490a1213f4264447e08f411d8230c41806f10c3c17b82f705ae0b2c15b82b305560a3c139826f04ce091c07460e8c12c820003e006d00a18000,0x285650aca1594232836504c8ff8ff31d96230c46186c08c3d187a27744b688c11122224437805f00b0014401f0038007000b0013001c0030003c00300000,0xe561a762b6c53d8a7b14f6215c413882708ce119c18382e705ae0b5c16b82d7058e0b1c16382b7048a054c0198033006600c00100020002000400080000,0x498e48389070ef21ace33e43fc87f90ff21fe43fc87f90d6211f020203000460064001400280000],
   #[0x8a86698168235a9f5c432ac17b7d4a7913857ad54d0311e3000000000000000000002d5eae30ad5fae319d7ddd7dc9dbca792d6e20f630f4f0019b559b6d9b9400007db7,0xb83d530450548f95ae542b642b6d6b45e8edb2052bed30159aad06f5f474cd14cbfde8ec8f0c8e65a545af94979c979d67f5f1ad6b4493ac93accb8c5a4712bed76b4980ab48ebb5a4ab30d51a559a57db4a8b5f2bfa180b5bee3bd09a2b693818d8c24e060d8aeb66287b1ca2202620221fc61fc2202620221fc61fc21ed61ed21e761e721ed61ed21e761e7212ba71231dc3336d7215,0x2574891c891c992f9ccc8bdb2ce82488b02383321f698550751208d2a7553052bfd2acc2e7d5d0560ece3b295f6bb5a722d57314ab3583b54c156ab4afb8d6948b357314afb42416d894a9d4ab355097205621b8d6b0,0x43ef23e519d8aed6b3298c5580b831c5cd53dd417c051db4b07546f71734aff54cd54f7174316fd62274273564315e30b31087770ab0d5d0d630abf2ac8e95fe5e522eea55461c22,0x5cc70036fefa0fd6acda7a464fbe0fe215cb2ed20d8a15cefefa2a4a558267f620ba222620223f92028b153cd5a195a9f108d079b5a0b6d6b6da95a195a0b5a9b5e7923471b090e815edb6f8754df5e7759330e7375db169444145ba5aad0587398b56a8a7f103ec5061c228fb28a7e54a9126f43b09537d1b5e74b575732d51a5308d93964e4cd85a5ed1f646c9c0c8a4c5c4047d90e3b09f70e3b0,0x18ef694d51db2abd24eb23472abd7c9f7cb326ed26a726ed26a76947694d6eb774e7279fa6b9a960a6df8fa623e9983ea1bea6a1f7bed0a1f7bee6a1f78002459a00493a5b92ca732ba73a530944883d9be9f9216d2215000d0015badc82cdd39c735463bdef042aed24eb245500f36980b1af31b02221ea3b6a3ae980a3c5a3c4a980a49d6235211f533893cab13f569514ecd7f2703d703c32b5f2b552373235f0847084547cd2b892b8901291b091b097b59846d4a9d846d7b594e8f1b27799d,0x11f3493ac6cec3f353014444c087de41664dff10391113462126e543ef1573157320b7368d5fdf3e235e4343ef3385633963394c093c1f75d1582b1d7d1d7b1c27235f220f1fe51d2100d31313b46d130f30b970aa7103936574d7367a5175f07b367a5051db7c892655,0x2fefac2395a4909d823e8a1f7b93b94a65795547b429ace87ea8deb056743f43ef5e5551ed0d570a752a378b9920b9b65e4f5299113b47d111f345b3d5bad5c43838f2ee7b7b1b7b7a9608105b8468e22660020e51cd513a34e1d59555af95a9f5c4311f55f8f6a376a370444c8664b9c4b334ad4c443c2a9e0ede109d7f7c43e538745e5b,0x8afaf6ca459af229a809a76ae97c8a9c8ac88afad4fae21c8ac8f1f929f800b88655fa55f62b428a8ae773066646bf4cf1085c4843c82a981b343ef51db745143ef8357147cd47ce414d004426046594ab64ab6547acbb943525575d483451f30d5d546f48b352c158f138c543ef2ba7219958f190536a37,0x221e224e3c7e3c7e3c56a3b68f9abcb6136a41be34c88ca8a47cd69df0bc86b53ed46a8f9a9166bc52c88261570f7731a78743b4d388a1af21aeddbb22a0019ed99ed9b4aaa6718887b4aaa6e9b45d905988939b919b8790cca3e693a58887888783acf888795609059ac7888f9ad29655825582224e416641664166224e6a524166d2a2d2a2670ab1e20c77baf0af08a3e69560a8eda03c9059ac789ba69ba19ba69ba190599ba69ba19ba69ba19059c829802f08b4a2b4a5af14af1ea3e695799489b35a9411b3d29560a45984a5ba73955e955b9550bab9955e955b9550889d8893af22af23af14af1ea8ed90728f82b35a8f0ab3d29059a96081dac127905790549049c16d905790549049889d8893af22af239b9f9b9c9b9f9b9c810599b9f9b9c9b9f9b9c8105990729072ba7390729072bab9af088d3beb1e206a37,0x960cf9ac94e40e27cbd34bd1c94fcf89cf6dc94e4f8a4f6e400006d2606c0e00003b113b0b02f4d39192f47016b1016253b113b0b39190003b113b0b0253f391925393913016b1016253e293db93913120a690530369303607036930360702e958ba5887db223af238c18ec57ef766eae6cbb7123705b727de3b113b0b95931c8c9c899966c4d4c473482ce0485314cbd3447340d4a4ce1590f4ce14d4a4abe4d4a4ce1483ace07cdebcf48cec45c854ae9c8664dc7e439ce27ce25ce22ce20ce27ce25ce22ce20e463d3cfc252c252c822c81dc822c81dd7f7c00252c252c822c81dc822c81dc443c443c443c252c246e646ec246e646ed4745475d39adeecc443df73cdc8d39acad3d3cec443c233d1f35eecdf73e093ca91606e5dc142284243445042354148c549a5475c47d402afb3735,0x7b0a0a89a94a4599099907dbaf5a459b4a88000179dc451c451d22cd22cc3d8439c522cc82cdc85522cd2016246d7f7c3ddc3a1d7b45a77c69fc663c473522cc542c542c4d9c4d9c081d4eeb2a5d2a4729ed29dd48b314b0462bb5c2b629b62af63b563c966b3629b62af6b4f63b563c9694b47cd48b35c435fdf83218bbd58f151db021512147042b5c432efd081d081d2ac5159b03bd5e555a9f66af65db65db20b300389f388b3ed720e54c53,0xbcf6ebd2ebd6ebdeebd6a3b6a3b6f76691669166f766152a152abcb6a3b6911612961296110f51db110f0ebea0419c9222dd7d448b3094b122cc252c891b833948b347cd024459560a8efa8edbaf6a8edc0d99c62baf598eb90759c6298eb8887a3eca3ef98eb948b9fdf48664e3148665222cc75c866425c425c5222d22ce0edc83b4e314c75cabcc41a4a3e690cc9c6290cc98eb95609576c0d9c0d9952b957995628887bb82a3e69c629435d451cab04c75cc75cdd060c85476c443c85ec85c484ec840c84ecdd94840d22cdeecc85ec84ec840d22cda5a4be14bdfcbe14bdfcbde4be14bdfcbde4be14bdfcbde522cd22cd79ec83ad22ccb98cb2fcbe4447d447d448b311b12df32c4f29132823122ccb98cb2fca44ca08cad3cbe14bdfcbe14bdfce31431d7219911f52f852f7f2a572f852f7f2977488b2977891b0be9094920b348b348b352c151db2ac5375b75f175f151db51452ac50be9110f1353,0x179cd79d424fbe564c1a5440228e7a4625122852762e7622250ac87abd5abd5ebd6ebd72723e723222b622ba22b64332c176c566bfbebcfed2a2c9a6c87ac87ad46e321e907ab21eb21eb21ec9f7b7ddb45db21eb21eb21eaf3baf3caf3fb45d80190f590f590f590f590f590f64fbd90f48e048dfe564d90f48774876e4fbddafdd93c84e484dc840483fd90f590f484e484dc84e484dc84e484dda64c840483fda62c840483fda634840483fda64d90f590f484e484dc84e484dc84e484dda8dc840483fc840483fc840483fda8dc0238721e35e775e795e7f238721e35e775e795e7f238721e301d7b5a8dda8dda8dd90f5d874dd7cdd75d7c41c19c006a370179e579dcdca4c3e4f48cf48c02f3b979e410642824f416d8179fe564cf48c3d231a5445e795e77264eb21e9f149f149edc9edcc9f78009593376101dd55c19da8dd79e579dd90f45e775e79761d643d5e778339480764d3215176bf0451d20155aad2015736d79e579dddd545e7f21990055820c87ac87aa41a41d6bceebcf2bcfec87ac87aad56c87ac87ab9b6ee0b14e714f200127debcf2bceec87ac87ac87ac87abceebcf21f149edcc19cc19c9f149edcc53cc9f7af3baf3caf3f91c190ef841e255ee900b23ae0bce6bcea433241d6cf422b361a623a7a203c9202c50b44a2417320aa95ed1700f51db0ec0abf464f3d5e732199694d0376575eb40a951db3e2920eb3db9480b48b3833348052aed00375b5e7b75eb93570000003c8b3a933b1b3923219920eb3c8b3a933b1b3923114752c111f558f111f57dcf833983235e7f7dcf5e735e755fdf97419741114782ef,0x20c840000000000000000000000ab04000000000000000000000000000000000000075f17f7d5e7b52c158f12964a967ac7cac7f8e9e8caf8d1bc09090758caf9bad91a390ee8c779bb095609c139bdb9bb09d8d88fa9576956ca0a8a297c8eba5309075a402c8ebb4a8979e579fc877447d463bc8ac48905fdf48774876d9abd9ac44874487448744824451dd7bc8a3c887c451ce314dd94e31447d483add7bd7f7d23e5483ce314e314e314e314e314e31523d523dc00083ac451d5855af7c83ac451c83ac63f463dc84cc83ec451e47052014dd84dd6d79fc06a3770674817481d24eb234748b36a37643d643d643d643d000000764f76bf643d643d0c87ac87ac87ac87ac87ac87a0000157980000006951684b68bb58135e7748b36fbb,0x2e9fb74295395b08cabe24bce61b6ae1eae1f0ec308daae1f0f6308da9a029a02ba7eba7ec1b6c1b6dd0add0af493043b043b0b730b731dd3250aaa36aa8f08ab09370f56570f2b87b16984d6f4d01026b7a680b65e80d94a03648804d012680c3b0c3d8c678aa97a6b7a680b648b62d978faad5aaf8b697b6ba8316995df567156b2d5df55c3dd2d4f0a26c916ce36d75821d216e46d675a878ee924a140e350df359c559b7712770e96e85021ec61e95346566de32e633c534661e940002cecacd8ba5abc28c10ec2dcace2c774c942ad65ad68800000000000000000001676633c45afe5c240000000000252dd7d5d7b40fd5d7bcf48cebe212961296ebeaebda07eaebde7a4675f183392ac1097b15608ab05d7c5a544252c252dd7b40fd5d7bcebe25582d46e7a465582d46e2199044f6a373afa90ccc19c84a584a5baf681fabaf79d7c4ab05c19cf48cab05c19c4332089ee0ce75f5219983392ac1097b15608ab05d7c5dd54abccabcc09fa55e677552af32af3027e957980eeaa41d706420426641f61099907d8007a527a427a5e7a527a42558201e949e909e979e949e90800ab0403d293d213d2f3d293d2100f4a4f484f4bcf4a4f484ab0403d293d213d2f3d293d2100f4a4f484f4bcf4a4f484000020eb37293d293d213d2f3d293d213d2f3d293d2130f93d293d213d2f3d293d213d2f3d293d2175ed75ef75f575ef75ed75f575ef75ed75f575ef75ed75ed75ef75f575ef75ed75ef75f575ef75ed75ef75f575ef75ed75ef75f575f575ed75f575ed75f5832d75ed8333833937293d293d213d2f3d293d213d2f3d293d213d293d213d2f3d293d213d2f3d293d2130f93d293d213d2f3d293d213d2f3d293d213d293d213d2f3d293d213d2f3d293d2175ed75ef75f575ef75ed75ef75f575ef75ed75ef75f575ef75ed75ef75f575f575ed75f575ed75f5832d75ed83338339,0x1b1297fa92f3af6ba20b91719152afe8b454b201b27faf94c0a09c609bf1bb34afb59e139d178c9cac9d600002b87b2b8ab87ae9fafb1b0a4ab9d81d93dab7cd906577d710f3959986658e455df593945dce2ffc356c5ac57b5dd9a441b4323c585f072e50cd29cf101d688b7ac34eb37ac31fc14d7b7ab711277ab729cf101d5e7100817b85118e3b91d78cf187b18cf171e55d3f60db62d36e85,0x85e4853d481d20c54455da9d428d4335456d4684dd0b0b730f6319e31dd2a4165207518536933063762f76bd770376055207517b511576a782917669821d04d79774776bd7703821d3bb90051157a4976693693306376bd770300c2922903bb539893c0a9bba3bb34bb34824348008291082911dc9cfa2cf794fa2cf794fa2cf794fa2cf795bbcd472d46155c3d5c3d74fcab64ab6574fca7eca7edddcc9835dc7ddb65dd1dd9a54615472cab64ab64a7eca7ed214dddcdd9a5dd1dddcd4615472d214e08d54615472ce705ba14da4cc18d046b043aae1f0c4eae1f103eba7f103eba7f0c4eeee7043aba7eae1e2c862f98884e5ba1454e4def57cc5ba140208d55c3e0876005e2ffc3866dd0a34256e85821d80c381093425495b78517a49688b2f6bafb1afb18eee4e704e23ce124e2dce03c036252ff5,0x1233547cc1da9d3405bbcd666566656cf56cf5836d8b4c4d016e852a89697d1bf72ff531115f316e85570f5ed576a737c14d0176a72ff5013404004d015d3f6e852aed2ad96e8576a75d3f51f35d3f6e85570f76a777070005ed95edb017aada2cda2d405ed568f168f368f768f93470b463800cfe2009a02002680800002f98af6caf6d99fb992996e99617c9429be088b28c1b6c19eae1ebdaebdb2a3e62156199af442dd0aa3e6082355f31570f688b6ef3270375232449261322a52ff5260d5f31821d7c5b37bd37bd37bd37bd36252ff55f3176057605762f762f2197219721972197697d77732ad90d894bfd57cc60875d9cdd9cda22ddd45bbce071e0834984d7cc5f18402ad12acf4d037a210ccd0ccd28be934b4495b2903a88abb81c774a08744d2748315115821d4d0351158291513d4831434d472b37c11d815d8bc1d815d8bc6149,0x1d3347fb4d8f400570f01836c3749840f75d920c320c1237895c3d1b75d336103e11bd4bccdde678bf11b76103d1a55d6f400dd5c9c65eadcdd049c0c8394ae1e4e0641ca60db316980e96a3a5aa3fcba66ba2fba52c207bababadd83c5f9051646afb779a3fca383ba2fbaddba5aba66ba5a800023fc9e679def9baba9b49e679def938ca397ba5abd5bba5a9ba0a174b7799b289ba0a4adbc5f9b289ba0a57fbd5b9b289381a86ac14593099381acccc6af93099381ad9ec7ab9309881ec80440d1eed27a0840f570f8b978bdd5d574395375737573757375702a252a23570f5d3f2f6aaf6bc10eb16990abab87ae9f9bbcda5a5a5f4d89574fd7cc5a5f5d93574fd836d8b4da5a5da9da22df16dbbcd836d8b4ca6d4a6cde145e9255c3e0874144e5a5a423bc5f316e851c656e852a252ff55f316e85,0xea46ebcaeb3ea46292bab3369602b67edde68ff28e0ebae68e0f084aae1e21f68e0eba5eae1ead362cde8e0e8fca5e715d6b175f470747f9573557355735752352075e714d6f477747bd47076c05570f2b87af14a7178869886a9a37af98b742a979b4daa3fcab87900aaccdaccdad9fad9fa383a3838feaa383a3fc904fab87accdad9fa383aea788ff2d76edab641be4e06e96a2f98aed6b06daed9b742b6adc1dbc1dbba5ab4308893903daed682103d5c3cf39576ccebb576cc1a5f40570f01836c840f1fa71fa5,0x87b831ca31761fad47694e2d11274d6f47e54707821d135bcda4dd2d47fb5d17cd8f44d6f828b4e3347074d6f74b51e2fc7ab711f9525752c06103d1bfcc42c03817006e856eab821d495d599b4b015b3f11f95d384835c9c4da5f4a87dd2d4d894d8951f957cc5bac425e747e574e127196ef374cd4d0123f2a383ab87934b40ae1e9a02a6d20dc3e0e25d2d5d67dd48d38bc81e534051c1dd4a51cbd1dcd0d3611ad44e4df0611acf17e8fca47f975293d5ba3f2a0ed51fe5d4a447f90570f23f2c1d9bb06bc28bd24ba91b742a383ab87a3c9bab9a3b6a3fcab879be0ba94c24ec207a930bd2488e5f081ea4c2a2724e2a476f029b4baf29a12ba5abd249b499d48c536920e5,0x684a6846ae1ed60e9a0228862883250a10b110af5b398bff1cff20cb1fed51cb1fc11fc1577d361b34458c948ff68c5d8443c441406b26eae6036e96a8fcaba7e1081e6e924bce4bce5e425afaba7e562e3cc53cc93baf2103d1f9420595d2f,0x4bf72c2d204f08044752375a93ad49d7b535bdba1535bdd26ceb2a3f82596d37936c394d6f13404203a34c48383c363c9a02702e21ea5a57101d4d0183978ac3,0x4a75836c464d20bda1d535bd7add7add7adc210917a357d8c23e2d0bebde66f76711e7092711e23a6453e453e253abffed15e9046becabf56bffed2ce6f76716e711e70920bdaa3cfa353e2352ecd26f76241782f6aafff9120a428a41193cc8defc5264a7ec979c5fd55faf025dd9cd85a1bc541f3f5bb478c5a3c577b3f8b3fd817c857abc2a4c862229ee,0x2f98af6cbb2795419503a41786fcb2aaf2a690a306482f570f6fcb0950a862204d2d093ce60db7747482f4867570f4145c14ba9068769d042ee90cea41a776a0224121157773520d4d6f0482f774729069b1297fa803bbab7428000250f1f44bb4eb4bebba5bb37b06da906bb4e80000003d5bbe5c824179bab8624e1e5e9e3b94fdbbbabbbba716b4eab40a88a7c2f6a90fcba5a9134b40a870e2bdaaed4edd0b1dd269bebe4e905e02a7315de41fa69be693268d263babdaabd1a5e8d11f111d35f8b3c2739c17e4f14cb12b914cb12b95e8d14cb11d312b911f15e8d,0x37dbac45af11baf486989d49974fcde5c2e9faedcbb6db77980d1eaed4ed60ed94e224f043abf16bc4eb70705170516dd0a53f6edb66e853a097f9509b5b40aae9fb742a890bb27afc5bb538340aaf9baf98b7eba8ceb40a88e388e490bba457af93b1a0af9b8c1b6c116bdaabdb29ade20ce1912f4de2448b06daf98bc28b779ba9192439bdd80be62432aa1d2dde6784e2f6c932ab06dbb35b779b445924380984d7b649955836caa1da22d7cc4979d8d04,0x5b4d688b5e655e015d3f5dfd74b56b3d47755fd15e4b74b583955dad83fb3169ba5ab454b59ea3baafe8ab178aa1c20aaf6dae9faf38ae9f8c96810748bcca385a8e0eba7e06c4ab077072a38c1836b04fd4d6f0bd56bdaaed4eee6b103f1eae48155f318349834b825317cc5bd0dd885d48c1fc110516dd0ade86dde70516dd0a50fd74b5296b509f821d2f46bfdd97cc42f6ab3fd94f188ee9075baf49c3885f3169b35f8b6c4176514d0167fb107142eb588b,0x21e20bb5abaae409e23eae85ec1b6354e08eea5d3f69eb6ef323baa3ffb445ae9faf32acd69008b5839027afc5af13afc5a92fc1b5c1b5ba179027b4be9c3a894eb445ba2fb1cbb583c40fbc28b1a0b169ada6974fd1ffc979dac1c2ed20fbcb5d8a3ba8dc3cdc246e16b3be6e96ba7e41d231061831af00a3ba9792e0a2e207e0e55200d8d058b4d6d358fa4c18d1c1d712d1dd58f7d6d34bc970516900660db5e47,0xbafaa498bafbacca8c18dc24d37cd894efecda4d78a441c50bac6e7c2e8adb3eba7e047c94775752f76bb4544baabba5ac1afc1a8bd63a38a5d55e207d836c11dd4ac9c60c6900647074775881f3a5ab06dba5a91dd5d705d2d54f1dd78544cd44f54f1d48ae207ded7c5d868eea5d8683552b2774b574b50c1b65d3f,0x6933381d1e671643928592f31a22c75fc775a736a97ee0c7bef2eb069a2f37acd0a693ad56b632b62aa70eb631ad56871a871a86f7e56321bac80080e8557949fd1c1dd92d1c1d43f556bd74fdc71544e5535c,0xae1ed35e3b7633ba0f2ecd16244922a54bad78514d7b1dad4f15175960db752307372e7d24b7932ab3ababbe80d63e1d0a1ce253cd72b32d35ad478f618d00c2dca9e3870bc774adcd854587a596764dcd4d915e1455575557534046c9508fc59ad4afd31a089a023640ab87c7abc9798e809542c6fc9,0x39689c53cd915c5b5b205ba15b36dc924b18cb18cb13c4bf7593f2cecb307887886f4acd68f26a680b324907386f4ac2faa86a40096278824acd6ac9fac9fb66da400b640961785b263225278d59d959ad6c836cdb59f706efacecb32882d58d7e9584b314a40093e1acd6b314965993e1b640b8a793de93dea878aacb938b5c53c510c4e8c4ac42e7552b4,0x2d47ab87b640a252b62c9ddab686ad47c3d8acd69b4999baacd69775b66dad47ab87c42dab9bab02aacbb641b640ab87abbeb640b6ab8695ab13acecab1db686b640b688b5a7812fb74292f39b435c6ddc925b5ed2e25b4bdc6ec921dcb45b205f4855574daf6a986dc6add0a7c5b4edb098d098b07e907e753cd0e29edd0af0a26d2624cd24872aa9ad00bf6aa9d7c37daab2993cbc2895beaabd99b6996e99749761972192fdd6b4db204176b447b5714f1fcb176b4d902cc8ed90a1cd215d614260bb5ad9022afb6c850e695ad31a9736409027976b4ac0a352e714f6c850e6923e75dad7529,0xda4d5c3d8ebcdd2cbc34ce6434acdc9d5434bbad06c5cc2dd48cac0a69e322431db302acb966b4886c34ad5c3c7a8c15c3c59f76cdb21111e7d0d2b556569e3577d0d4f5597324d332b309f3af13755310d301d066fb714f15834559755652cfbaa86ab8780ab2eae1e55652cd6b3a09e699d5e9ee79baa9ef28dd0ab07ae246cb4b0f622f22c572b6868b07abad6572f59d92f239b0bcb7cc57c7583d5e6d51855a492f22bd5ba87eb1a08b07a2cdebad66c8315cbc21fe6cdb337509e7b303b66dacecb61791218570f5e6d1b36c6cdb573b570f0bfd55435a78c762d58356765565d5c3cac0ad906d9b6d8b2aa1aac6ad902ac6ad9027382d9b683ff0f627382b492570f6cdb,0x95fa95fa95fa299695fa96ae288295fa96ae28826fb26ed2687a679a6fb26ed2687a679a777262a695fa29965e2e9a02049ba2a7278fa786f09b695fa4bce0bbac24498b212b0295595a6e5680c4eec34ac6d0d66511db915814ae1eab2eac0a0ab2e56050af36fd31ac5155ec6b946d0d22436651,0xdaf6aaf6ab82ae1ec1b6ba7ed9b6daf6aa1e847eb5a65be6ae1e7772b3b2ba7e73dac1b66ca2ae1edaf6f56e7c2a85faae1ec9d62cfbacfbb678af30af35b0feb103b1fab1ffb2b0b2b5b2c5b2caab069cf69cec97619757b169b1a0b1a0b6408b3ee3678af30af35b615b62ac5a697619757ac0db275aefe8ae1e4bceb3eed902bcc2bcd65fead9062ab29542d8d05a825583555c555c55844f9edb4dc37ec167dd60a5a69c2e0567dcb834b7e515955df5b20cbc54bc04018d04eee4cee508fccadcc9acc904bfd58d06270d6744c18dba14bbd5674555ed57056b4d75d567655c8da74d542d55ed5705609db205b36db36db5ec4afd4b6d145b144737cdb7d0c10e8a20ab878be62204a2022c9bec592dd0a39a2399e08a6a57e83f6a815ca9a02,0xaaf6b482aacad3a2422244863b66049bad912c9d60aa16aaf6ab82ce36d35edaf605be2c9cad912e28e46c93ca91db33add03cd13e7946c9495d2f17310d6d7b3e1542fd570f69d5169042e9f8843c66b567dc0174fda8f466b4eed55835b0841542cbbac6f3db5ec1c5b4ba24c15d3404b2cca87d583cb90cc15ceb75568d5c3dc625b5ec0f34cf73cb74d583d542da83555edb36db5ed55edb5ecbfd5b3c4d5be65a365a916435acb175f63e3570f64eb101d101d570f570f6a0d64eb59f7570f6a3d423f557b55c1557b55c11d9f570f6cdb6d7b,0x5ba6c682d85e8986c9d6ab82d3122ebe35a6cca30ec27cd6757e6e467b6666bed9e2bc96d5beac0acab2d8aacb42c9d70fd6bc9ebcb6c6a2c6bac72ec3eebb8ebc96cab2cb429c3abb96bc9eae1ec3ee1a5ab04ae2daaf32afbeaaa6aa16d4125d4e5cc20000d8feaaa6da6eaa16e46eac0aaa16e2da5c8673daab8275ba5d4e5cc2aaf6ab825dea676eaaf65d4eab825cc2557b0d92aabdaa85b546ad208de78df181a62353665ba2d2095594661510f759f70bc5cbbcd6b4cc0856b4cb7c4b7c4f78d6b4cc084423f2eeb41e141b52df12df132dd552b3a2f369364eb3aed37511b2516432e0d2eeb87ab2f1787b133a962d369af1941,0x1b4dd537d07b55c3cb7cd6765542cbfd55f85836c69ec6a746b1d0654284d6b4d6644bb2d9d0cc304cb9e1d7e1d861d85b4dc4b156b4d5f6ceafd5c3c890c4a7cea4cce74b0c4b7cc665146db1b07106dd2005b20d676567dc6c1ce96a9742fcb2b3eec3ee756266aa66beb3eee2da743acd66557b716d6a091c8323471dbb2703557b55c16d83724901583deadcc584c584001b60dc5b5a8242ed6955955c3da62419655b0c457092137550b55c12e61570f2df155c1024dd1b2d6c816c8d1a9d6341015705b36c00055c163411d9f6c8d1be3550b5dad14d72dd363ed875f2dd3,0x36789b20465bab3b2352e5feab3ee352eb3eeb30ea1d235ba9d4e203b076e200636828362a9bed9e235bb0b66654e187e83dab35ada6eb27e9d4ebaaf0b66654eaa1a187ef2fa73da83da66da654e2cc2acd696e9ab87aa858d6e8d69aa858d72b7cd9554d542d55ed543567dd38756764aa16aaf6daf6557b59f754df16e996e49bc8aa85c3d5957c958595848dd0a6fce6fa65be6423f55531c831dbb1fd5155ed5704316131612b232b193161316131632e0d2df92e0d2df983b331613161550b18636c811a9d41ef60db67432dd35d3f74b5379112c52df3,0x2f1762c52ef9155955c3d554d542d676555ec6b75388da2edea7c2bdd55ec6c95542dedd555ed542deded5c3c7fb4abe4abe49e34284c9e34282515bdea7d542d542cb7c5542d542d542d8b3d2db4108fc0ba9c2e05676599dd5c3c504c00167dc2cd696705663c59f7550d1a9700004d014d0100002cc2816765b08c174fc00598f60db0b35a16705340566b567046a5d6735c92534055c3db3c574fdb3c5836e357c00059ad1670415c3d543db4bc6b946a5d159d67ddb3c5b3c565cd65f5668d66dc3814000167dc1663db20c8dec839dbe844a7c402da69d5435ad3d43a440c40002cd6967041542d5435b48c8dec839c000b35a59c1570f59cd6d2f570f570f25e732bf25e7550b59d96cf1550d6d7b550d6d7b59f71cd500154355c3db20566b5d7856765b205e5f4b3ee570f59f700550d32dd570f6cf10e0f59d9550d326d2df3278d1a8b1a8983b559872c4f2c77104954df2c772c6332a73293,0x41b545736e85467551f3764d00336d423f336d550b369b9721b876b87891208ed9ae9fb06db64091e191dc91cc91c7bd5b972191f3aa85b8769855984bc3d88696b87880187c9859bd5b995baa85b870c35b9121912082b87b640a68091f391f2bd5bb67296a2a57f955895834bbcdfdb4a18e1ec400cadc34c55c3c7f8d542db60c4a7db60caa64b7d61d8dc5b5c384550b6c5d,0x1bee9ddc97959a209ddc97959893aaa6b58c988d86b3ab87abe8ac0bb6ceac1f9815b65f9c749aa6ab879892ab8798e998a9abdcb6b9b7d58736b696b7ebb7a3b7c6b6ceb7a3b7c6bd24987e985bb65f86b1b7ebabbeabbeabbeabbe8b3c8bb9930e8b3c9c789f459ef2a0dab7ebb7428b30e550b6cf10b6b77bb224175f71add2df15d3f1836c1a976c8123e71b254d012d812d6d2aed2ad9881f87b1,0x30dd30db70051db3226958172ff50d67220ab7218fd690028e4d8e4aa1caa1ed84232c255aba2983198318ee4ac47917190279002830df30dd30db89d38a253c953c0114e3570f577d8b3d6341583f470119c719c525e71d8518b4d991d988ce704d8956184000015c3cf3551bbd260c15df58e558f6c7024675cdf04f2f56185c015b8a4739d5df58d040583f6b89588f583f6fb70439343230043230556b556b6b37056436c0b31d331530d532e510ded89c931b5318b58412ff56e8525e7634103121311f3c273121311f881f880d577d885b37df885b3443634119d7381d17752f0f42e9,0xa87c9cf6073535bc90a221e23eb9b1e4a76d8458b3f28de88e1686b3932a953f86c0be3f842d8400a21095008b58b31482ee22edec5a6c682c3a209c5a0c1b6c2920bdf2becebf5abfaedd0adde6c40ec412c7fec802cb52c40ec412c7fec802cb522ed6ae8adf1aa95a3a16aefaae1edfae4e1a3b0a3a163a16a2725fea5fea5fea5feadde661fa616eaefaaefa60c660c6df6afa3eaefa000ff725c7e5c73143eafa2884a1a3a18ce009ade3b6638faae1e9a4ef0a2000087b14e314e332e3f2e392dcd2dcb2e3f2e392dcd2dcb02c9b2c952a072a0187b1881f0d67,0x1208d219d20bd7b657cc440244185e9d430ac320de9d5224423a423a400a87ca73e087520bca654a64ca654a64ca81ca804a654a64ca81ca804a654a64ca654a64ca81ca804a654a64caa0ca81ca804a654a64ca654a64d224522bd2244344cc5d4344d349d4da5e9d430ac320c30ac320e08741a05429e6453e4486422a0d02b043a0bdaa905e90ce7ff37ff58aef8af1801f380d482f04315f271a12bb10c578820326043cd205208c116511651219cbdaa22e26902684a65ba65025ca25bea595a58a20ecd23cf63d4a353a358ea41a4886487a4886487a453e4532453e4532bcee2f8e8241780d3aae00a232623a6235223a6235290a2703a702ebdeebdee28be2576ec9e2e02be4e2e02aefa2e02be4e2e02bb5a235223522352915e90a25f275ffb6003766f10610c8353c1577b6e85149912f516b173a7090708bf4d6f69bd7b07,0x144195a2958b958b95a298ba98a398a398ba944a94499444946b94689459945c944598ba98a398a398ba9441946b944a95a2958b958b95a2945893999458a680848231643765176ad0509f02411a4289895af6caf6d9ff54e074e05c979cd204d095d7a57b657b6cdd65208d623dda9cdf05a6cc12145a0560874cef4cef4c864c866043c0e2f4e1e64af4c5c4c5c4aa0c9046780271026e96d02add0aec96bd56b0c2eca2ed5aee7abdb2bdb62afd312b5ed95edb164349b3495b928537c137bf23e7149f519d68150c3f0c8f,0x2aff0625262562137213721092109298518b88d094d08d6184375904724471c0b706b62ab62eb7121db21dae1e0e1e022392238e69d569a705b835b155b175b890ed90ed70f070f01588b0e1c458615e475e6510f1807747b9810f0efb0efb0ec3585340d18a894769366d2aa32a5d366d36672095204f1055104f1055104f381d381710551055104f1cb71c711cb71c711067372d36e72aa31cb72a5d10611cb71c711cb71c711067372d36e720951cb7204f10611c711c0e9c0b882a882a88278e5b8e38a3b49fcd90d05cadc0a84cdc0480146e526e4e2eab8b3ca5b892a1310f1106d2cf296e24d1ec8014cb5c43c441b4434578a41c275d8d4d6f5b8933bd33bd2ad9434130635d015d01115711572e117fcb25e787b1805b80c9805b810f2f1b2f1503290353,0x105168ca959371051675231683d6854135bc1b2ad6a4d5df5618e2cce30bc0006149586359435a05616f62d3619909ade15df563b400bb5a18525618d618d8b4d64dc62d32ceeb77fb169ad11ad1f80bb5a000c5a722aeb40ac5a6b422c5a6ca86ca86666265d71a52b3e265b2745ebb631a52aefa4a2e5bfa5bf6616a62325e229adeac569adeaefaac56ae4e2d629adeb056aefa9ade9adeaefa0df20df2bb5a00554d562b000000016b1000005ac55df55df558fd553535bd67a535bd768400000745e6d26ca72ca769ade9adeca5edf42db42dd3a000000577d8ee96fa14d6f6ef36da1334f330932cf334f330932cf334f330932cf,0x8b4de2fde2fde2fde2fde2fde2fde2fde2fde2fde2fde2fde2fc611d0002a254823136d132761314d6f4d6f1bbcde574b86e1ec61ec44bd5e9261ec471f4b27d6a055df4135bc167dd677564dc3785852576b634ce310d6a04b3ee2cf8ad40967dc59f1,0x614960cd5ed72bbe88a65817c722625c625c6756274d6745ebdae0bdae04caac2924022c292f17eaefac29290a67cf27c9eb0c226a22616577d0126cc126cc12755df5d48d233d26e600bdddc5e2fc86f49373005e905e919e01e29de10d0d1dd9a5bf94845d26e544fc980600bdd33d26e600bde2fd26e544fde56d20bc8a448a3c8a448a3c882c8814e83ce824882c8815df55e2fde2fc78a73c538468278a778a7,0x37eb8c23a4532d15e3b76267e3b7602bbe8133f583d2d9da6b7b4d990cbb0988e3890cbb0a491b2b08e87a491e2fd76359d9c9adec292bb5a1279449b31dee45dad6131228f231122cb6149577d012f5265568cd619f7433,0x6ef3829168a948b12899a47ca89fbcad9b4ea1a39378a4fe8577d48f9802f6ef32011049b577d49e5513f22c378a7093a293faf4930522934293ba429aefaa093a2f0d6c2aa08b2dbbcdd9348abce8bc8b0c49a122cd49a178bf49dd236523656ef349b3401784caaf972f49293a2f1f660c6758a45daf4927476921edde6da56126e385adde6c292c23a50fe50fb02ea308ea899914c82d62a272535211de48fb30f916b1135bc5ac4a6a416b14d6f4d6f6fd7613111717503,0xaefa4d6f7a49577d20114d6f8627577d2011200b3e1573e5577d20111c334d6f5b515c3326553e52a6b787d0a6b7a32f8fa28f68b7979348a6b79b879b1e9aa088939b1eaeff8fa2a6b79b1e9aa0906590088e5b8836824fea42fa4d9a429a3b9a4d0a4d98767a4fe81fca4fea6b78263bcaeb454baa5ba91ba91825dba91a52aa4fe8a78f005ef2badde640220936ea96d19a4caad19a702e453223111c0b8b2b4b2b4e8bce8bdff05d935e24c8a6529fddee5e2fde10c8c45e29c8d95dfad296d27f448b17a49233d472b1214c2bbea4d989af6176e535bd26cc485326b7824e81fc891f649b304c7795b,0x132aa6b78fa990519653b297a6b79cb1dcb1c7fb47d148fca8e4a8fca2d6201bbaed681bbaed6b963ba91a6b7c774a8eda6b7a6b78239582ec68836883691dd2aefa77729ade1051902e8ff68fa2c774a32fc774c307a32fc1daa6b780e8bcc18ce8bcc18cb134ae945ac4e8bcc18e0ed45ac40472501cb1d1f9535bd38bd36e595a595ad5ee536ac039b8000e58ecad2cad70c1eaefaaefa2d62dde68eee26552655577d577d6ef34d6f1fed3a2f652f465f1f9b72c73063306353f347774d6f36931cd8c745f039b8e6c63a2f81cdd8b4d1ddc9955d67d35bd1ddc7fb47d154fcd35bd35bc832d2d75316594bde2fc9955bbcdd564995594bc832c995535bd5df40000577d465f472f577d465f00465f4d6f465f3e7b3e5174e90963b1d179831a6b78b58c313bae89ddc932ab2978ff68fa2a392a6b79d179ddc9831b297b9f6b963801051902e8e8bcc18c7a64802c802c802c7fb47d154fcce8bd76b51da55df5197cc18ce58ee752e58ea7e6a7e70c1e745ee58ee752bb5a8cbe60c640bae7cacad2cad64146414609ade3297b963b963b963a9f9a183cb364b47dcb1cb47e189ce8bcc18ce8bcc18e183e183e183cb134b12e183cae94ae8cac94ac8e183e183cb134b12e183cae94ae8cac94ac8c8044802c8044802d35bc8044802e189e183e183cb134b12e183cae94ae8cac94ac8cc18c41b4419c41b4419c41b4419ce8bcc18c1be41bcc1be41bcc1be41bce183c72c700df20de606f906f35dad0ccd3a2f30633063370136bb360735c1862730633063,0x2ed9aedcb5e380b58b51b80d36634da8d466351a976c576ccbb6ebb72d4a2d34ea1469adebb5ac29200bb62bb6e8f7a02cf28086272cf12655369f1e9926b7b519abbeb529b51fb454914f8ceab8b68e16b4c5b4ea837c1560d209b10c4e8fca1051a3f2832979051840ba47e51fed205d1f45,0xbae6a26629e38a816144cd4f04a60ea2f6dde69372de5eb11eaefaa816aefa3779b9efa392aa0596df5cb1dd31dbbcc6ef32ca72ba52ba32b252b232bcb2bc92bc52bc3828b6767291e8fe0815b895b895b595b5b601b529b3f189adeea465133293f9678a9f996538a65a9ade144ccdde659f73797a90eac9b95df54c74dde6a4feea5adde6752f6ef3,0x2536c19b0c4e742e7772742e25da25c6bdae9adebdae594e25da25c6bdaeaefa4532bdaebb5a453200577d0005dad0be8ec0869366745e1f2dc061f1774749b34d6f3a2f3a2f5ed912ed12e35f475f8d60436089828b21971a0d5ed7613122993e7b3e51129b11f33a853a3f223f2197828b3be53be54d6f577d577d3bb97a496b3778bf23f9577d577d2299789361f14d6f63ef577d577d62d361155ed74d6f62d34d6f5ed7774761f149b3139d13015ed78ee93a853a3f577d39b377478ee97d2174e9,0x9ade745eaefa6d260009ade9adeaefaaefaf086dfaeef46aefa2d62191eca4aca722d626d2660c6445243fef08632a0a89eba919b49b779983191889165bba391889165bc21bd2494a9bc21a458a4d9a52d911fbb81bba3918890cbbbffbc21bb5ebc45be5c804774843d8809366265581558251828b49a17cb91dd1c00001e2fcf8a40828b0000f854f8a446861d179d119f0a9f0abc26bba8be5c9ee89e6a9ee89e6a803e293e2780cb8111815581c7820d82513dd13cd53dd13cd529fb295351330258ed26ccabb4abb55df40a7eca7eca54ca54e58eca864a864a7eca7eca54ca54e0a2d8525daf44a8c167c5a2a4c18da62c590c1e2fd833585248bf48adc1a2a4a6a4a5fd426418525dffc005dad77ff68a15ed718934a5b234322a512f567495ed768a95ed75ed75ed712f53a853a3f862739b3,0x24dfbbd1bc5fb779a4d9bb818263825dabbea4d9a4d0af6d8263bc8e9359bac0a4acb8afb7799554c0fac1489008825da8399152914c9c899c89a4e490cba4dfa458a429935e408bd48abc85ac850488fd2684937eef46ef46445243fe90a6a2664caa447e90a6223f49bf77ff49b348b1495941b745953dd18291788b764d764d654300001d48c006ef348b182917cb948b100602d231d22d7231d22d7784d7751775362d348b1000005133805b805b233322ed3ac53a7f2a19796779696fd7509967492299229962d36149764d219776a76149090d21393a2f4efb5233611d01e925e22d27444bd45ac4c5a6c292ed7ac292c292c23ac2625432dde62d62c5a6454a4caaa266c23ac262dde6454a18b4c30a4b779b779b08eb098944e944d944e944dc0babd249554955395319530c7748043d88028999554955395319530a4d9800026b7abbe8403ca05d500b700b6ce6e7a490f492aefaaefa807940ba9e92423bd76b423bd76b6016e016e016e016ca7edff9ca54e0044048b115df448b1176b522c60944f492805b805b29fb48b12953402dc02d94fdc02d86d2660c600104a29ade87deaf0eaf12a2669ac69ac69a9e9a9e87b100000000828f82913bb97a49789378a74d6f4e174d6f582b577d577d7a493437344b343787b1344b34374d6f87b17a494d6f577d577d6fd7,0x613120fb3ab1577d0021df577d37c1344b00e172e1724016c2923fdabd6e8e4af09a450ec05ae4eaebf2ec0600802c8a65852582a51c95d7e5353d35bdbbcc9f05274545ec131dbbcdd48e0bbd4f048a649addd45da2848a45a2850d350d35d48d208d35bdd72dc57d8b4d26cc0201175037517750375176ef30004d6f0462222fd116588adc462222fd116588adcc5a64212ec9a4212ec96ec9a62d348b122f577a34ff1210977a3048b148b162d322a53a2f764b62d302655223f4fc1229949b9828b3693306362d31268449ab122c6001d22c44e19577d77b94d874d8901e29c7893135bc49a1126ac9162577d21797155216f715f3157314d64eb,0x176b42dbeb6c4b5aabb01b1698cb2a4f29ae0471c42e97aed8a4d0a89e8bb5a68b360cd6b2568af62d35aff68af68b360cd0d77176b4185252684a864180b52685a2be00bcb2ae514e05d7359376b253dc53dc124d9b0a4803066bc53810c4ec23ad152fad2fad2faeaf493250a05ed7862768a9136d37c137bf357d74d5321d37c1,0x67490007523817578bf4fc1824f5db137a70000624c000506d506d4d6f51330513d513951332f6bb169c313b3f1a4d9bb26a9e0a899a89e905170516cfc6d166d16acfc6f8aaf8b618a798a6a89c911f94a9bb2683bd1ba068477a89cc549c017a89ca899b09883866c19a0586d00853,0x9ade9b869c129b860cb74cb5c32dd32d70cb74cb5c165696538595a594e1656965382a192a130a864a84c2a192a13065ba65ae196e996b865ba65ae0b2b4b29c2cad2ca70b2b4b29c150c9509854325426150c95098b588b58837983768379837683798376a6b78b58837983768379837683798376837983768379837683798376be9f809ade86824bfef8d69adefd9e9ade4d6f577d4d6f577d764f49b5518322994769803321032ad72fd72edb2f4d2e51766b06f312fb0ccd06f30ccd602f4d6f4d6f26554d6f68f91cb71261125b303d0c1f4d6f577d764f37bd0e19c774c774c774c774ac3280000000000000003779b779b779aed6aed6a458b63fa392a39298a998a3996b914ca3ba5621c5ed95b5158632c3c9bbcdb624058494774bc5fba91aed683a91adbeba9191dd2ea4600,0x306326554d6f133d10a9652f654330fd176f176f5861276da6b7839ba6e1ac3085ac53b6d3b6c907d35bd8b4d5df535bdec2ded45f01df1349955f1349f049955e9253b6d3875796c15df5969535bc5ac5370d35bd35bde2cc5ac427f727f727cd27cd4e094dc37ecf241f2fd72f912edb2e952fd72f912edb2e953e271370d3825370d5df4f89dede49c355df45ac49955e9253575370df4fc17750b588bba935bc5ac5370c5ac4cb75f4fc4edb4d6f577d4dc34c3b4ba94bef4ca54ceb577d43413e8b4edb7d1b26552655796d26ef26a94d374c3b30637a4926ef26a94341265526552655265526ef26a926437cbd30d1308b304330d1308b304387b12fab2f652f352fab2f652f3530d1308b16b165a72517586102718a718a718a718a6b7839bac3093b6d3b6c32258b4c99548fe530ad349e0a2ce8bcda4c4c3b4e314c3b4e31,0x1f14a6b7b779abbe8c49535bde9255df49ade60de9ade0068f8e3dabbe98249820c50f986f986caed6986897db981ea6b7a6b798da81c4a1c4a7c523063306326552655586d586d5dad32cd32cd32cd32cd32cd32cd8aeb5dad26554d6f4d6f265516b1577d08e70e0f4d6f0c8359f159f130434d6f084d7a4932d732d77a4914557cb916b10e1b16c7153f157d3063654375234d6f,0x22996a7f1c0b59e76b2510676f690c18cc18c393c38941d0e9810abbe98da98c5802bbe9f1381ddc9998a1a699758b589cdb9c5daed69b0d9a8fb0a49ee29e6499bdb836b7b48c1bcc1b5b39db78cbcbc196943334730c730471f471ecc5a630fd30b762d36cbd2e336ef3577d6cbd6ef315475861006ebb577d6f690c670bbf577d5649265562d3434d706d71156ec75dad6149434d563b6ef32299200556496dbf1cc30d1d1c7d0cd71cc30d1d1c7d0cd715484335c323e2884c3cd143e0869a60c660c6624a7772564930fd30b757450e8bcda4cc1b4bc9476cd35bc135bcc10cb26cb254a81ca804359c2fb757d157d12f3b2f352dcf2dc92f3b2f352dcf2dc987b14d6f44cd1db330432f3b2f35577d303d30370ccd16b17ebb4d6f,0x1b6f58171ab52299574517f1030b70d1f44d97209335515f45e9255df5679d5dbdbaeda734d6866efd6eff434d0000c5a6654304d6f3063577d586162c96dbf01c3362d357d13063586162d34d6f57d162d3434d434d016b159f159f7651b652f314758ed577d2655586159dd59e74d6f6b1b229f1c0b55216fd778b31061554759f7583571c555214d6f87b1439516b13051304b04aff5a051cc34d6f1cc14d6f43956ef387b13e150d390e1b26d7327b31d35861434d62d3306305a957ca5164b154f62d344d903bb93a2f3693434d3a4336a7337b5dad61491d7b6c256c271c27588f6a7f0ccd66576a7f0ced0ca730e5309f0ca73051325d0d3b30e50d9b032dd26553051303d16b13051303d2cad32dd59f12a19333132eb577d,0x3a2f3a2f327b3693369358ed58ed32cd7d3f16b10e6d8aeb4d6f3063265516b10e0f8ce9327b0e6d0e0f434d32dd5a93306326550de30d9b8aeb7ca546948000001f149f14996e99bd8c9ecc74dbbcdf2941b6fc6ebb0001e924000021ec40434d58615a051679dbbcde924c9ecc9ecc9ecc9ecc74cc74cc74cc74d679d67dde925b6fdbbcc5a056dbf1fa91f01828b001c7b6c97828b4d6f3063577d577d8a216c2332dd6fd7577d200516b12a1f2a1f0e0f583f6c971c318d5f8a1f06c9701cc11c7b200501296c978a1f577d3063828b86d584e90f61cedae2bae2884edac71c594be1e1e34a594bc70cd94bc70cc8bb4744474447444681400476949fd0e4f,0x13758000006e526dc64c312bbe8aa395df5d48d8b4ccd55d48ce87400577d62d35fd54d79674365bd6efd0e19b3f5aed6b09bafea89b9899682eda003f678b58809862fd9eea46fd76ca86c5a6639563db649164d7154730f9581358132e075a935a953331434d5a935a953331434d5a935a9559f159f759dd59e71681568140d9ce36f1a1a6b7a3836df86ce71b78d0d356815bd1c16a4d6a55b6fdb39c071535bd63b5b78c071535bd6655b2f5bbf5bbfdbbf5bbfc02d4996a5436738dbc6869ade8e0db7e1b39c6de3434d5a056f4705a935a956dbf6ce701c5577d58ed6de301c5577d59956cbd6efd6eff6efd6eff00b5265a955dad6dbf5dad6ebb1105110361496dbf1105110361496ebb6ce71b751b6f8ee96de38aeb1acd1ac700001665563b404d6f004d6f0000000001665563b40577d00577d00000434d0000000004d6f0000058614d6f00000000000006cbd00000000000434d0000000000000166550d34168141692c00007a4904d6f01bbf5bbfc6efd6eff06c9706cab6ef300000000000434d0000000000000166550d34168141692c000087b10577d01bbf5bbfc6efd6eff06c9706cab6ef358ed0005dad008ee905dad000000006149000614900000008aef8af10004d6f00000008aeb6cbd6cc34d6f0006efd6eff06efd6eff000006dbf5a935a95167c567dc0666315d6869afa7e0833883388308830820ce20ce20c220c2869a06662628e2d622c30a6b7a6b7be9fa1a6c57789ade9adeb1da193d98e9a1a68643a62ea00b3e2b3ee00b40addfa321d58ed27c14d6f3a2f33315a055a056de3,0x62d34d6f6ef3306300004dc34e0962d34d6f6ee762d34e174d6f8ee94edb928511151115577d4d7921994aff5dad7ecf7a49577d000135bda2bd99446234804470cd5df535be0a25fb3d35bd8b4df52ca0049f5ceee50e0e098c4caab11ece8633aec5a65dad4dbf0e2f2643,0x586162d327892a90bd24b77ea1a68717ad02b77e8589b0b18a9c720026b784dd64d4a4dd64d4a4dd64d4a316997f54aab55e1d36fd36fd3b6d35bc0000001370c13824004d6f4edb4d6f25e724eb004edb4d6f0000000003b25be5bbe5c8980a9ade86a221a3a76d8ea46bdb29adea4ce0135bd38ec3d24ba7b89db61bbcc4e4713b6d3a3d38ed7b65e925f2ddf2e40da4d3b6c013b6c4d6f15098000039e5ba63c699ba9181386bd24bc5fa76d9b499cf2c4e354edb000000000000004d6f06f97cb926eb27897c297c4381737c637c734c177c7362e500135bc7a4904c057c734e47,0x347c3255b6d4866449dadb6ae2baaf12ce8661f2b3e2ddfe1c36b3bab1dab0c6b3e2eca69c726662b0c6f4924dae64ba90464e3eb3e265ba00cca2654d5e4d517758f7599f0b41e191eb3ba6ef302d149998802cf8af6ab2d7b169996bc551dc1b5c54de48d22bc2a1316b12433bd24abe5bc0f953b9518848670c346d0122a8e61f2196e93de8581358132c4d9206ac309a2bc903426ec23f2c5a66efd62d3,0xb41eb41eb41eac7edcea120e12260228c216c07cc31f3b4ca14c7749955208c016185bbcc9c749c749c6c9c6d35bd35bca1eca1b561858b4ca56c9f04a285f554b0c29ade5c365c0e2411996b84838483842989c72120e36eb02e6904609f9a6042b3e25c6610a60fae0faacb7a9d1e50f6187e11deb3e20aefa453ea0ea2bc3abbebd80ad2aabbea618a7ca983792758e3e865baaf0eaf127c2a4caa512a5126dfae9ade4e3a4e3a52b652c24e3e11d2a0ea54264e37333b65bd1061578757897005577d24eb15df58b4dbbfd271caefab07eddfee082450a49d6af1260c60af0eaf12b26eaf1267431643,0x314737a1ba91804d6f6c4f37c137bf67612e1b325d59f12b0b2b0b1d48ccb5d618564dcc3951165b0ac32d7588f59f758616c55577d59f11db305535135bcc875d3ddbf640e35b8b384e5bd24a71b9e924272cccecccec0752316b11af700369374f757892059586358635a0f,0x3b27a250b808b808acb6970dbf0a93baa6b7c3d897e897f2a6b7983197e6bffa8aa6a64a6e2a6dfb2ec9eb3e2aefaa17a4caa7c4f143eaee2bb5a9ade904654265166191ebb5ab0565e8a5fa25f9f143e03a2206662bb5a7c2ab3ba1bc6b0c6b136bb5ab3bab26e65aeb1361c220730d677476cd973438bc38bc937221df306f586165c31d3f1d3f1c59c58616c4f1c71676159f10aefa5861,0xaa6a9adea4bea60e1606b3ba4486448243364332e2ce453e453e453e453eb3e23b66f492df42d34eb3ba9ade3b66d6ea2cf8a2669c54dbe84b75cb754b71535bcc874c5d4c874c5d567751365d74d5df42bbeaf6cbbb0b8b3abbe8b3e2dfb24dd6af0eea46aefab3e2dde6aa6a2c863692abff860ae5e8a584258425b8ab3e25bae5baa56165616871660aeb3e2d9c2d9c2aefa4f823a7ecbb6e2a6b0c6577d586326b7b7ebba91961855e24347c1a3e44cd6f9757896fd9512d44cd1c336ef31db32703577d87b16fd75789764f0dfaee33edf2e899a5e4a61f22e1b1d0d27750d1f,0x11cad76b5678cccdc1ad21db532de8e19b2deac30935bc4dcc5ac4c8f4367c75bd109dbee430b70135bd667d5df5cc2c824c,0x6f7e4e5a369310b509c1087749a978ad486761370268c1aaf5aaf5abec326a2476429a176b4499f836f034d39a7ec2476d34ed6de1aa8c6b6f,0x90420a2d99441a3dc743a2c21b4f0824d48c46b3a8b3a98c55b37fb380b7e5b7e597b5526a5bf2510a4defd950c4bacda4cc18d208d7b55267c2299229948234a0d11f111f14851134f229f4823154715475ed540ef5fd777471441129911f15ed5375531252aed814d2aed814d062d3139916b148af134f13094d6f065a3306361eb046a4defcc3e522bc17d145f8b6b3749b9615b615d61a161a378935fd5577d22f322ad,0x16b1613161375861098f577d2aaf3a2f12f512f50614961318ee95e81913d4dbd1999177553b745170a312cad466d48f9752f6f2d526b09bd2b5b698b29fc966f8a462ea5e527aa7bebb5acca2d466bb5a936632be33c2e57a1396bb5af02252755db940fb10675db9106b,0x53ad3a07177519992d0f6fd753c15dfb405d3e7b3e816b2153e140f11f448dcd4b29e103e142cfa261ef617f617fd4eb617ee1ef4dd2627d627dd4f054edcc3e4c3e4c3e4c3e54f05acdd4f054f048a7c8a7c8a648a654f0467554f04ac34ac35a75535bd4edd4eb54edc910c90f503bd1cad4f054f05acddacdce8bce8bcc18cc18d35bce8bc9bbcc18e189c016b15771106d577106f95e475e015e475e0110fb10b55da1106d06f95e475e015e475e015c6f10fb5e4710b55e015e475e0157715dad6b375c796b232cad40ef0737077d07374d6f077d07374d6f077d0737077d0737077d0737077d07375c795d755dad6b37077d0737077d07375c795d756b37365b355f4d6f40ef365b40ef4d6f6b375d755d755c795d752655365b365b365b365b355f355f355f355f6b3716b18ee9656b53c165714d6f8ee94d6f3e7b3e1b3e134d6f85f153c753c116b116b1472b2cad2ca78ee98ee985f185ff86134d6f1775023ba535bd35bcfa0535bcdd5d35be3ba4fa04f95cfa04f95cfa04f95c0,0x2310cc87d950c1db322e10e131d6d61495261030a4b0a4899f8c29245329adf168f1886b42236eac292359a1afab89e04d6f61494dbd4577c77484cfe2bbd852535bd618cca1cc77d4f054f04c18d602d4f0503bd4f1cd66e4dd2d5025a16598a5a16598a6a8139f9390984055dfd752d6989526b850140a385f12d0185f140f1434d37392ca7828b85fb39b739b738bb38bb37c1472b37c185ff83b983b9373937394d7985ff1c711cb70e38872dc38e21cb71c716b376b376b374d6f6a7d6a7965710001bf5c8255947d9484813c8a949954dd047f647f5c3fb23fae1f311f2f0f988f978d944d944d554d555acf5cd35cd3dce4dce55d125d12dd23dd245d7459505950c01497c053070000040ef19d566593e813e574d6f5ed953c16b373e813729657153e153e317756b214d6f8ee92d0f,0x15734e31777b004c31665165b32655240d3a2f36934c314d2d665161495dad7ca53e8b3e8b3e8b3e8b3e8b3e8b6ee17ecf0fd9eea46384a395e4e2ecb46aefa4caa758a74fe6e526dc6867e2d62c5a6cb4ac2929adf0e364a2e2ae69adf0e364a2e2ae69b6e2eae5bf6f17e7ba279aa77cab3e2b302b2da1e2fd8524730c71f567c5677567c56775bbcc5ac567748a658525c59db6d536fc4024076cc8b8c71c4367d0c4edde631778ee98d5f577d,0x2da89e6abc5fa89c9476d76b41b541b041afc18b41864185d5df55df45d7c1b541b041afc5d7c18b41864185d76b585258525e9255df5e92576b5e2fc9954da4cc18d30c5de05e1f4009862fd9efd9efd9e9c3afd9efd9efd9e9a5a03f67940593f0bf3e86149577d7ecf4e1d7a497a497a4961495dad7dd507da501f5ec015df400007dd507da501f5ec0138755df5301d3865f1cc079d0577d0c8f4d674d6f3a2f7a49577d7a495dad4e1926557a497a4925174b994bdf7ecf7ecf61497a497a497a497a497a497a4926557d1b577d26557d1b5dad7a49796d6149796d4c274c314d5d4d6f369330637a49577d4c316d8b6e87828b3e293a2f36934c31614961496149265516b104edb4e1d4c3178bf4e1d4c314d2d3f67bf67abbeb169816569656816569656aed6b1698150c950c8150c950cb0a4a618a696be9fbf5db7d0a618a696a618802ed68030a4a593b779bd248e16be8e8026188b588b58a70ea61884fee4f9a973297be992a99b60c2920f8e0bb5a98629a5afd762d622d629aba8716577d2ed6a709a613bf0a9e32de9244c3113b6d387530c5e92576b5fb3c9c0d2e652f7d3255336c15df405dad7d417ecf4db904edb4c317a494db9261326132517251726557a754db94dff2661265f3a2f36932feb2fe92eef2eed2df52df330e51773577d3bb963ef1547004c3162d3062d4f9d752d752f16b116b1018b548c5e325e32c5ac45ac4652f07c77a5b,0xe2cedde6867eb3be000000337b8e2cec5a6aefad9062d620282a82974802618b8b383fcb169c313c145abbeb169b779bd24bf679f5b4572256ce5692c5a6ac7eb07a384b0516ea464dc64d3a1912b07a385afd9efd9e1aa65e4a384a7796776ac5a67796776ac5a6c5a662d362d362d3624d14514dbf26eb26a5426b3be53be5614972b526eb,0x43d8c6afacf89933b8b39831abbeb6ebabbeb779844d842984778429aad3a696a696a899a8b2a8bdbe8dbf0aacf8abb5abc0abdcabe5a8bb9444944189adea2661dae1da2b3e25165517b059f150732bb595e046d63090d576b2cf8b68e9833ab98ab9884bfb169a618826b7aa62aa77abc0b8b3abbe86688666acf8a70eb0aa82ed6b328935bc9ade9c3adf4200fd9e1ba61b8a1b161afab3e200bfb6b3be16274b18e00059df2cfd86c586bebd249b27d8fa567c58fbdbac5d96567c4da4cda4c01e9255df4004d6f3267323d3267323d59f18a9f8ac95dad5dad104f331f3365331f07294717d96cdbb8465b332c5,0x2e112fdd2f973029301932d72e114d6f2e1b37d34d630ccd00030213bc53baf577d563f0cb5d09ac9bac9a94b89cb844cb5d133dbe85585c5ac4aefa2ebe2ad7abbeaed6abdfabbeab1babbe9831ac15a7b7aa92a2b089c2899f88788855be52be5bac15abbeab1fac15abc1bd24a6b79831ac15ab1fab9d9d179b49bd24b7d0a6b79d179b49abbeaed6aed6a6b7abc1a6b79814980c9f14abbe98319831c3d8a6b7c3d89d179b49ab1f9f389f23a6b79810981097929792be48c3d8acf8b8b3ad1db8b3872c872cacf8acf8932a872c8b3e2b3e2b3e2b3e2b3e2667665ea0b3be77722cef8723870e87a497a4987b187b13a2f36936db50059f118b4ccb5d35bc4ac44a7c38bc59f10e0f6c6537d337c10e2f8d5f2e272e1159f1,0x174d9770974dc145abbeb3e5b52f8830978e86ae9770974d8000576b577d31234aff3bb53bcb3bb50828b3123306916b130f930b387b159f1828b3123577d4aff306330f930b3577d6a5f6b3d62d3563f577d6cd168a96b3d563d3bb92f250bab0d5d6f9759f14d6f599f59f1059f1582b4d6f6b494d6f59f16fa1000059f125e724eb582b7b5f7c5b2e112e0f2e112e0f87b14d6f7ecf1d2744411d013021577d3021570559f157134dab6ef30577d38038b2aee2de58290cd30b3e2b3e2c5a6aefa9adee2cee2de5e4ac5a6aefa160b119a000b3e2dde67b5f4d6f000006ef36f9d2703577d6fa13bb93bb90265562d37155056b15b3f4d6371670ccd,0x59f16b4737d3433f0c59e667665eb0c565e0a0f49207992481ac9ca8836aefaac12036ee15eb41e83828482e15eb41ef3f2c59e778a66771a6677961f389f23c67cc1459d17c3139b49c3d8c3d8abbeb2deb2de86ae98318dd88dc3b28dac159994d5df4334c6ec55e0c76d558fcc18d5dac6c25994c334c334c6c2560acc1a558fcfa25aced5e0d5cecb86cc445c59d5e0d5f1d5e0d5825a865584db2acbc94000167c560ad58fdb345b3755df470b5b36c6754622cc18d946d58fc6d3c015df55dadace473dc15f1d603415f1cbc956035bac5ba9dc59d5d74bcb4bc74bcb4bc755df5ace4ccee34cccbd51045677de924ef2ceed4cb5e1ec4f9c4f91cf834f9c4f91cf834c46cc43cf804c3e4c2ccc1bcf804c3e4c2ccc1bcf9c4e754e6fcf91ce754e6fcf834e754e6fcf9c4d8e4d88cf91cd8e4d88cf834d8e567c4d88d609dbecda77558fd5df55df4675558fd9d24bc946c9c6a9d950c740558fcc18c70b470dc70dd58fe0a2db194bc95b4e4c14461f2577d2cad68a96b311db51caf577d583d59f1577d23e5,0xc084c084af8e0bbe57b6d683d67c58b4c75f5584d58fc009034997d67c5e90d67c5bbf55df46a9c00000018b4c383d58fc0003a021b51471f3857ad0798b4c0df4cdf04df4cdf05bbe4df4d8b4d67c61ec6357ccb5ceee4cb5cb2ae0f0558fd5e0caec623355df58b4c72bceee4eee55f1d60349035f16dbbcd58dcbbe4b86c018b4d8b4c2cf88b2a8b1fb169977c977c977c970d970d970db169ab1fb66898a5c77498a5c774c774acf8accfb8b380000e2ce19c6193a181ef49217caacf6ad820b35259f159a9176b58b4d67c493ac9035b6d58b3c76cdbb855ce5be5c2eadbe5d54d5106dbbdcbbe48ee987b139c987b1362d59f13bcb3bb571673255322b00441b658565a3563f006cad333b764f0d1964a13bc53baf312330f3828b8627826385ff0d5d87b187b187b1577d0059f1006a9c00590c000074046c9c6b7cac7e59f12bbe95dad9965b1956cfdad1d67c476ccc18d683c84b47404af8e15f1c6c3b17011d0123e55a0f57c7426b333b32f5,0x1fd1c3139ee59e679de58000001de59de29dda9dd79ee59ee29e679e649de59de29dda9dd79ee59ee29e679e649ee89e6a9be99be09ee89e6a9a1b9a12abbec3d8abbec3d8c3d8c3d897fa977cc540c5419be99be097fa977cacf8c540c5419a1b9a12abbeabbec3ee996b994298ee999d98319831997aacf8acf8acf89888abbeac7b9ee8bf679831983198319831983198318e198e169f0086478644a593c3d8996b801893b7798001ee59e679ee59e678a34abbe82cefacf8abbeb28dac158aefaaefa37eeaefa77727772062466246582b31698e13ac14b59c91f2abbeabc4b7eeb169ad9f80b3e2af1223e5154711f28aa398b3d5df5250a003b66c5a66ef356136fbd5c3f5c3f5fdb5fdb70ad1547582b2c15ac1591f2abbe92068002b1fac15c3d8c774999d997a99629be78f7452bfcf7440160acef2ceed4f8040c18e189cc18e0a2dbbce1ec63ba64a14c46cc43d13355df4f354f354f355bbcdba9d946db75d5df4cb5d5d75c59d45f4334d4f1d58fcbc955df54f1d44cd5e0dc59de90d5e0c357432241776ac7e563f563f0c89563762d36d6156376ef3,0x3625362535293529344b2e072df52df3344b2e072df52df3344b2e072df52df3344b2e072df52df33625362535293529344b23f923e723e5344b23f923e723e5344b23f923e723e5344b23f923e723e500006c4a0d8940001a94835290689647f20d6d23e711f280344b11fc80d6d23e711f280344b11fc80d6d23e711f281a2586b691fc835b48f9c47ca164316431547154714692e072df52df314692e072df52df314692e072df52df314692e072df52df3164316431547154714692e072df52df314692e072df52df314692e072df52df314692e072df52df3000000000001d0100000001643164315471547146923f923e723e5146923f923e723e5146923f923e723e5146923f923e723e51643164315471547146923f923e723e5146923f923e723e5146923f923e723e5146923f923e723e5000000000001d01000000000002c860590c0000aa381547028d247f20d6d23e711f280146911fc80d6d23e711f280146911fc80d6d23e711f280a3486b691fc835b48f9c47ca00002c860590c0000aa381547028d247f20d6d23e711f280146911fc80d6d23e711f280146911fc80d6d23e711f280a3486b691fc835b48f9c47ca1d01000000e80800000000003a0201ada000e808000000006b68000000000000000df42dd62db6a2a8e2a8e2a8e77722a8e2a8e2a8e77726fa10dd621b6d41547154715473bb91547154715473bb937d086eb10db6a0aa38aa38a349be8437588dde66db51bbcc00d6d06b68b3e200c5a602cf8ac3b914c9002acf8803169b169996bb779989c9895989c98959942993e993dc577996b994298a498a598a498a598a4c577996bc577800211c51a465aeb08ab0a632d74b2702b11469196bac22ac298cb5d54d435b5611435b5614d61a435d435d435bc35bc643262e2643262e2643262e265ae0dde6dde71a66c5a660c6c5a6167c561a561858b4d61a561843169abbe80df42db6adb6a62d359f1716762d359df828b4c05314b4c0543ef0002cf88aa39ddcb169c5a3c621a783ac32af6cad9e996b82c32b8b3ab09865ae0586559f1586558610e2f62d30e1162d30d6d59f1229920055861586758698c437ecf59f162d346afb758b758acf8acf8ac4e98a7ac77ac7fbf67acf8996b96539509ac7bac30ac33ac349942ac30ac33ac34ac30ac33ac349942b8b3bf67abbe811dd31abeb0ce77726296b3e305170f62c5a70c4f0f6271677ecf59f1586162d3577d563f23e5240d577d0059f10023e5577d6eb1,0x144b50d35a28c1be41be535bd35bdde05de0594bd9505a28c9334921c8ca48b8c945c8dcd44b5a28cda4cda4cc18cc18dfb3e01ccaa8ca974aa8ca974da4c1df41cdca9dca9dca8c4a8c41df41cde01cc945c934c9235eaf48dcd35bcda4cc18c945c8dcc9bb49a9de5fd35bc59bc945c58c457acf9bcf9148dcc4f3d35bc59bc945cf9c4f91d35bc419c4184419c418535bd35bc9ade20ce20c220ce20c29ade20ce20c220ce20c2aefa9ade9adedde67c4e9ade2d620efa0e6e0df29ade9ac60df20e6e2d629adeaefaaefaaefa2ede4dc22ede4dc22ede4dc2b0c2dde6fdaa2a912a912a4b2a4b2a112a112a912a912a4b2a4b2a112a11828b7ed5144ac00059f149a16fd76fd768a1,0xb41eb76661f66cce6dfe9f9a9f969dba00000aefa09c6a09c6e000aefa006ee1377b8276ea7e6800004942a71da6b78000176b42bbe8000176b42bbe801bb84ddee0e9ee9fa69dc6868e9f9a9dba8e3e27478014f449db209efe0271da71d8557527e489c769db654269f9654262bb5b770b77bba7bbf5dbf68b77bba7bc02fc03aa899a76db779be95c406be9c95d3bebb976f98a69a6fbed0974c98a69a4ca71d9458c03ac03ac274c274befbaed6abbea6dfa899a849a896a6b7803a91800006ef32bc0817604cca6cca29af6af02bb0232d6abbeaed6abbec145abbea896a896a899a899c145aed6a6cbabbea7c283f5a899a8bb83e9a89995df576b55df541fd4225425544b544cc0000003a91806ef36653188d664f664d6543576b4383,0x62d33e293ac501688ccb8ccb747a4903c5fbc5fbc5f807a4978bf7a4978bf62d362d362d362d362d362d362d362d387b1862787b1862762d362d362d362d362d362d362d362d37a4978bf614962d394e1614996413bb93bb9367b334f62d362d38d5f62d37a494a93614962d361496149614961496149614962d3614925ff25033a2f86278019614978bf614900000010d04fadc000086823f110021a08868243414341007f4243474347434d000021a0886824341434100434110d04021a3a1a390d1d35bd03bc010d044341010d1c869a434d4d6f41e1010d1c869a9ade866a4d6f43474347434d3fa7000000000021a088682434143410021a0886824341434100868e868e43474347000021a0886820021a0886820000009ade9ade4d6f4d6f43414341009ade9ade4d6f4d6f4341434143474347434743473fa700000000000868243413f110021a0886824341010d1c868e434d434d0000086824341405b0021a0886824341010d1c868e434d434d0021a090d040434721a390d3535bd35bd077c09ade4d6f43414341000000000003f110003f59010d1c868e868e434d434d00000405b00040a3010d1c868e868e434d434d00083264193021a3935bd35bcfc440869a4d6f4d6f3f594347000000000000007eb23f5900fe847f423fa34d6f00000000814640a30103ac81d640ed4d6f0008326419301076c83b641dd4d6f04d6f428943355dd55bb355b5469134df333b913144cf340b65615dd50f670f671e6d1e6d8d3334df44db3db95dad36673701370134df8d33,0x43d8bc5fa4feb655b0a4acf880000030a4b64bb64bc6af9703a4feb655b627ad40acf8b627ad40b0a4b4e583d248d956b502b4d2b4aa3655ad40acf8b4e5ac6cc6afb6279e9242d3498525a65d67c40cb758b4c61496c4f7a49862759f16c97614932d77a4959f1862732d762d362d362d3154778bf78bf78bf62d362d362d362d33a2f8d5f87b187b15a235a2387b162d3240d78bf78bf240d62d30e2f62d38d5f78bf367b334f330962d3,0x31698a2a9f479f469f479f46b169b1698bceb169b169920691fc9d17c774c6afb169c3d8c3138ba3b27fb201b106b10699935e925e2fd85261ec61ec6189ceee58526357e35358526189d85258525852599447772c292c292c292c292c292c292c5a6c292c5a6c292c5a6c292cca23a2f3a2f3bb962d362d33a2f3bb962d3614962d362d3614962d349bf53c758615ae55b0f334f33097a4962d33dcb3ccf3dcb3ccf62d362d362d362d362d362d33dcb3ccf3dcb3ccf62d362d362d362d362d362d37a4959f114691443144123e723e5145562d314691443144123e723e5145562d3146923e723e5145562d314691443144123e723e5145562d3146923e723e5145562d362d3146923e723e5145562d332d762d362d332d762d38d5f8d5f6b476b4959f187b187b15b395b3b106100ff1000e5900087b18d5f8d5f78bf78bf62d30e597a4959f135d335d16b813bb93bb922e32e07,0x12a452a4c2c862a8e0f8e0f820f660f5a466a46660f8e0f820f660f5a45de45da2c862a8e0f8e0f820f660f5a466a46660f8e0f820f660f5a45de45da4c3a4c3a4a424a424a422c860a760a72c5a62a8e0a760a72009c2e9c3a0000c5a643d8bb59bbd7b0a4bd24909f909c803169b0a48254b8000ef5ec5a609f3a09f3a62d321ec47c4d00062d3018b4d8b4d85261ec4000000000a20d002e12c4c9f06005e005e1ec4000000000801d801b801d801b062d3801d801b280127f727d727cd00000801d801b801d801b07a49801d801b280127f727d749bf27cd49bf00000004313b0a4a4df9ddca58983d69d17bf6ac6afc6af9152bc5fb169a4dfbd2483c383a083c383a0829ca4dfb169b169b1699206b169a4df9152a4df9330ca7081d17c00d800000031699d17b169c313a077a4d9bc5fb169c774c3d8b169c3d8c313c3138000000240d62d34f9d86278ee900087b178bf240d3a2f62d38d5f78bf87b187b162d38d5f665186273bb93bb93bb93bb900aa3b1698a349d1782661144162d362d3614903a2f614961497a4962d3614987b1290f288f862761496149614962d3665162d361497a493bb9614962d386273bb9,0x267ec292c5a6c2925c665c5a9dba52aa9c8e9c729dae9f1ec29252aacb7acb5ecc0acdee00000009dae9f469dba9f3a9db64ed7801b337bbc5fa723a76b8fd9eb3ee0013995396d3e75877d8fbc7a75790f04e39276ba7c79e9243c5fa7ffa788801e925e2fd3e3d3b5d3e3d3ffd3c453c4d40149daef4eaf21e4f86c5a64f82fd9ecdee9f029f1ef4ea9c8e9c72cc0a09f3a09f1e04f9d1395c9f46000004e9f000271c84edb27ce813e3d6cfd54858525fb3d8526189d280e189e189e1ec58b4d852401fb3d8525993599361ec5ad0cf8a4eb15e925e2fde925e9261ec41865c1e925e325e32de325e32c5c045bfc4f544f4ceee4eee49984997d8b4c8cd48ccceee4eee47a1c7a1479f479ec30b430ac131d85258b4c131d8b4d937d8525e925865d86647a1c7a1479f479ed8f8de2fd609560ac78bf18b4ddebc551d8b4c18b4c000062d38ee977af25d725d13a2f,0x39429b3d99a7ad9cb4e58ebd8eb6acf38efe8ee9b7ebbeb6bf679961a26699619a129a119961996e99fa99fa996b964d964aa76d99619961b0a496e596d09a1296e696e596d196d09821a2669a129a11b0a4ac47b328b305a231acf3acfb8ed998524759e189d118c383c76cc383d174e1ec4cb761ec4c10cb45cb2b46c36614918b4d8b4d6c3d9944d095ad0d852599443b8de92569b497fc940d6cfd6cfc3d8cb4965d774edb10750e6d62d34b135b3d3a2f4edb341f,0x415d70dd6ce5163c3b453b6c383c3d75679c386ccb5c9f0d679ccca2683e683e8b1e65ba65ae1da2ce26659a659a9db61c1e684a684666628b1ece2665ae0c5a632d732d732dd5b395a055a05862762d332cd32c3364936413635362d354d3545353935313331333132eb32eb3331333132eb32eb78bf58ed8627862762d372b30e4f62d30b0c2221580f3d96ce599c5982d96bdb25c6a9c1e757167442b457365c3660b62d36c9744cd62d362d36149614966511db31db332dd32d7670f4edb44cd58a56b3b62d3458f62d362d300c5a6359f8712acfbacfbb959b959a2c7803959b959a2c79ddc8185c586141866585258525163c62d332dd32d718b4d8525679dca14000004cfdcacc0,0xb86cb81d6cf43bb93bb9458f2cb37d6362d33423287f34234aff4ea33dd12e1b18b4d50545104b86d970cb3ba59dd2cf39679da8058b4dc0148b8c944493f41e925c016189d54853caca79a9f1e8b1eb4b605c27b5f07f929e68f4923b9245c665aea79a8b1ec5a665aee2ce3b668b1e8b1e8b1e5bda5bd65bda5bd70a2e588665aee2baa14e150e9d46d4029db6b3bace270c4e0000f492b3bad402e55efa42fc2a20ce20c2201620128b1eb3bab3ce277527752775277533f533cb0ed17e15277527757a497e154edb321d321d342544d93407334f,0x10c4e4f825bae5baa5b9a5b9706ae67ea67eb06ba57ea57de4e5a5b2e5b2a5ea71dd30c4e5b2ef492f49257ea57de8b1e684aa79a5bae5b9ae566b67afc365a863cea0001970dcacca225186d187d163d186c19f51db31db3461b62d362d386270089b2227182266844d92271822c783d2480e566cb865c365c0e89b289c6f6be8c3e89b289c68c36cb8689da0093fa89dae00a3d668c3f0c4e0f8093e19187c9f0ccca2e4b68c3e0d094226c8d09489c61186c8c36aa428b028c3689c6406ef9825b3f7cc73d24c313c319a22ea2e6888568ae61115c22e3888ba8b9a088568ae60230daaa6c319a30f9163c772476fd163c88ae3e0a45c7716722668716753cd458f044d92d9fb9d6a30f9e926189d163c1dae0ac6e5668b1ec5a6150a0b67e1da2f4923cea00481e47f63cb63cb2c5a6a45adfaea4729c722d9c8,0xa82ed92e003648819fd459702aa6b65ec33bc33ba357d0c4f0f631abf1dd31abe7d1e7cc67d1e7cc70c4f0c4ea82a5832c292c292cc0a5966d862d87633f633eacdee61663169aa05aa0a8eb3aa05b8a9b8aeb5a19678b959aa0bb3289659b5a1aa05aa05859e2a942d876b3ced686a816d686c292c28ef17ef49229e6a02a85deaa0598598001cad5ca147a49287728772875287528772877287528752bf52bef8357835d2b4d2b47835d83572775272d271d3425342362d302832e1b2e1b2e072e0772b34f9d22e362d3458f4e394f812cb30706370637d6d005b39006a01232922e31d131d131d111d1105b3972af715332dd78bf78bf5b397d6d6a4b2e1b2e07,0x276d8f6bad9cb38999fab8e0b8e089d2a9f0ad686b0929df6f492b3bad7169df6f6360f6ca6db54e956b4332dd8627277b277b277b277b341f7d276713341f86278ee94edb67375b39277527752775277559dd59e7032dd2871286f28692867862754d9841b11325132cc874383c9d1f0ceeb61eb3ba20ce20c220162012a13ea82aa82ea666d716d71ad716d71ad4d30c4f0aab0c4f0cf70c4e0cca2270a270a270a270afc76fc7659e265ba6466583e7a467a467a467a4659e24652465246524652270a270a270a270afc760cc88ca4814c6356a33ea2fe214c6d92f0f868b2a67bb1abf0f62a82ea7fad9720c5a63cb2c2923ace19835971596ddc2adc97476d476ec79f5c59c003169877a5998554d56cfd551db0c400004014409c31ac315c3d743dfc2f0d8b4c2ebc3a44393c2b2c2b443a44393c2b2c2b458b4c62d3,0x3959bc5fbc5fb959bff6a732aaa3aaa6b5c6b5c69a118eb68eb68eb38eb3a72daceeaceeacf3acf3aaa3b661b5c593c1b328b5c5a723a9e6bd209ddc8043d8c3d8c3d8c3d8a7d1a7d192f392f392f392f39275927592759275c3d8c3d8a7dda76e80000000000001e2fc1e2fd3b753b74a20d551d55349f05ae2dae35551d551c9dec9e0c9df49dd49ccc9ced8b4c9cd49cb5e2fc9ca49c9c9c858b4c9c7c9ca49c9de2fc13e7530156ce401ae2dae356ce53c1c0167c5b30da8ac8ca4744c744c74447445a8ad99455055505c14f354ccda9a4a61ca58e189ca1a4a1a4a19ca19c9dec9dec9dd49dd4a564d08df8e5285d6cf55365ae35a97e189c9cccb6fc9cb4c8749ca49c9ca1a4a1a4a19ca19cc874c5d4b064adc49cd49cb49dec9e0c9df49dd5f485f485f49df49c9ccc9cec9cd49cb4cf2ccf2ca1c4a1be189cc874cf2c9ca49c9ccf04b3c53e74d86c9dee3ba56ce6189c014f34653c653c653c653c65256775a8059c4dad0d9cdd99f468049f249f0c9f249f0da8ad53640154841a975ad0c653c653c6524055216b8d1db11db15d815d87,0xa8a2267e10036400db8b9b8dd899fb0a4b0a4c00d94418019c4d8525e925e92600758524000eee58525e2fc8de58525e2fe0076006d8524eee5e2fd8b4de2fd8524e88cf854f8558524f8a4eb159c4d85248a64f804f48d85263a658524eee4e8bd966d8b4d8b4d8b4cc5a71dd2c5a6745ec5a6c292c292c292f17ece26c5a6ce26c5a6c5a6c292c292c5a700363423801b6149614962d362d378bf62d36149229f801b,0x61496149614961497a496149614961493a2f614923f9078bf4f9d801b27bf288362d3801b7eb978bf298d298d28e528e578bf7fed288378bf27bf62d3049fd4f9d487d61296149078bf62d3801b801b0a20d8b4d26fc0131d3e7521f521f5249524941e2fd8b4c00a20ca20c01e2fc7fed4f9d7ecd4a9362d3049fd6149801b7ec54a930801b62d33a2f4f9d3bb948714919801b2cad862762d378bf0004bb04bb78bf7a4962d348714919185252c4d8b4ceee5e925cbcd30ed3e75e2fe006e3ba53b5ddfb5ff0cf17e745e095270036f4ea93fa93fa00f49251070036ffda3a2f3a2f7fc37eb962d378bf78bf7eb900018b4ca20de2fc9a949a948de48de58b4de2fde2fde2fc7fed00f17ec5a6fd8ac5a6f4eaf17e0269762d38ee9790f62d317470a810a7b4f9d614916b113854e054f91614902e8e0a810a7b0a810a7b5445505514f05852429ed85254f044bd58525e925e925852585258524e8bc997cb2b5e925e2fde2fd3e7461492cad2ca7298d28e5287762d361494f9d,0x1e2fde2fde2fc010036c5a682729482913600029e080000028078400da515a51f9194919482549a549b1698024d9a4d9b169c00dc00dbbf6bc5fbc5fa09cc00da54980400d8a7829602004b2f0130353084013425347496024b01138342189e006c02006e006d21c5246584c5e2fd29f5e2fde2fc8b0c8af5e2fde2fc8b0c8af4e8e4e8cc4bd5e2fd27f527f527f527f6006e006e006de2fd8524cb8ccb74cb8ccb74b2ccb2b4b2ccb2b5e2fde2fde2fde2fde2fde2fde2fde2fde2fde2fde2fde2fde2fd8b4de2fde2fde2fde2fde2fde2fde2fde2fde2fde2fde2fde2fde2fde2fde2fd8b4d8b4d8b4c1e241e0c1dec1e241e0c1ded60441e241e0c1dec1e241e0c1ded79049a95e2fd51358526006c9a95e2fde2fde2fd8525e2fde2fe006e006e006d852585258526006e006de2fd26cccb8ccb74cb8ccb74cb8ccb74cb8ccb74b2ccb2b4b2ccb2b4b2ccb2b4b2ccb2b44f545c058b4d1dd30f62f17ec292c292c292c5a6c5a67772c5a6c2925106b3fa47f25106f4aac29225f625eac29225f625ea25f625ea0f4929626465245c6c2929626c29293fa531a45c63a2f4871798349197983527f53277ec53a2f025d8528812ed85242945262c0801b614912f523297a49,0x1e9254005e2fd3c3c013e75e2fd3b6d877d6fd5e2fde9263ba4614962d372b362d329558ee953c1614961497a493a2f3bb90d08d710c594ed70245c62c78bc5f81ec233eac7c6b7e662d3614908f9c11f39852467d585258b4c443c8fe48f9c443d85248fe48f9d852467d4e8bcb42ceee6189d8b4c8f9d85248f9c08f9de8fde915852585152a4db215e925852585244bd4000061496149614961496149614978bf78bf78bf78bf78bf78bf13852d37133f2cf16149130112fb12f513852d37133f61492cf16149130112fb12f513852d37133f61492cf16149130112fb12f52d372cf16149130112fb12f58d5f073512f5073512f5073512f54b016149614912c04da74da5d2cbd303534244cfc4cfd85248b8c8ca48b8e006d8525e39e189d5ffd6046006ceee426a508de6006ddbc5dbc5dfb585249a948de658d658eddfb49a94237908bbc8ba54f048bbc8ba567c462d37a4959f1237923f923e77a4912f5790f62d3,0xc2b0b830c2b0b830af3550d550d550d550d144114417a497a4927c162d341b13d413d413d413d413c453c453c453c453b4b3b4b3b4b3b4b39c139c139c139c138c538c538c538c537e737e737e737e74b274b133dd13dd13cd53cd53dd13dd13cd53cd54b134b137ecf7a5b62ff62ab7ecf62d38d5f8d5f8d5f8d5f8d5f8d5f62d31a975ad166511a9716431547146916431547146916431547146962d3550f8d5f62d300030a48003c5fb0a4816b108a7d852585245ac40229f49b378bf16b116b116b11385138513852cf1229f22992cf1229f22992cf1229f229978bf671351db51bd004a4304c0504d014d6f57eb58135e115e5b47cd0004e1d542b7ecf5e5b220b21634a434a437a498ee94a43,0x18b4cc5a67a497a495dad0000000067136c856c836c830ea300385c0ea30d9066c830385cd9066c8362d37a4962d36c836c836c836c836c838d5f8d5f7ec3721f6341643d651b62d38d5f7a497a497a4972337a498d5f5c255d215e1b67136651196b8cb74cb5c383c65ba65ae1c1e31698cb5c65ba65ae1c1e32dd32d70e0f18b4e357d790de925e925e925e9256a045ac4000019c4c00000383c01b155b20e357db20db215b21597045ac59825996de9258b4de9258b4c6a5db156357e357de926357d786d8b4e357e357de8fe357de926357d8b4de925e925e925e925e925e9258b4c05ad15ad18d5f8d5f8d5f8d5f8d5f8d5f8d5f8d5f8d5f5ad133b733b762d35ad18d5f8d5f8c2762d333b762d33e293a7f3ac53a7f372936e3372936e333b733b733b762d318b4c7a49164315472df52df32df52df32df52df32df52df362d362d37ebb7ec562d362d341b73d413d413d413d413c453c453c453c4539c139c139c139c138c538c538c538c5240d23f9240d23f962d362d37a497a497a497a4962d315471547154715471469146914691469,0x62d362d38d5f23f962d38d5f154762d38d5f16438d5f15478d5f145562d38d5f154762d38d5f16438d5f15478d5f145562d38d5f8d5f8d5f6c8310f110ab0e170e110e0f0e170e110e0f10f110ab0e170e110e0f0e170e116c830e0f6c836c830ea36c836c830e170e110e0f0e170e110e0f0ea36c836c836c830e170e110e0f0e170e116c830e0f6c836c834b0123e76c836c836c836c836c836c836c836c836c8323e78d5f27c927c387b127c187b187b11a971a971a9727c927c327c127c927c327c127c927c327c16c856c856c856c837d6d7d6f7d757e157e177e1d7ebb7ebd7ec327c927c327c127c927c327c127c927c327c18d5f00017fa977c970d970397fa977c970d9703970d970397fa977c970d970397fa97fa977c977c970d9703970d970397fa977c970d970397fa977c970d9703970d970397fa977c970d970397fa97fa977c977c970d9703970d9703bf6896579654bf68bf6bbf6f96579654bf68bf6bbf6f96579654bf68bf6bbf6f96579654bf68bf6bbf6f96579654bf68bf6bbf6f96579654bf68bf6bbf6f93e293e1c6afbf6893e293e1c6afbf6893e2c6afbf68c6afbf68a580c1dbc6afbf68a58099b3c1acc6afbf68a580a599a59ca92aaa6c800001b881b8acf8a91ba9208c332a4aa052ea976a98aa9b210020ffe1002963a0ffe964696669672b3e2052ea976a98a100296120ffe961e1002963a0ffe9646b3e230ccaa6c830a2a599a59caa90a589c6afbd26bf6fbac8badca0ea8707acfb8292aacf9a76da74a93e083ffacf983ffa26682a6cbd24a580aa86bd24bd24b641bd1fbd22acf8bd1fbd22acf8acf8a0db9f149d62c6afbadc9b9493e493e193e09b9493e493e193e091abe9db66e524f924f864f8246afa76d846afa76daa86a91b93e493e193e093e493e193e084f924f864f82a976046afbadc8aa4241b144ed000000f47e7a452df308d5f08d5f0f47e7a451a978d5f4b017a497a498d5f8d5f8d5f2df37a497a4941b17a497a497a498d5f8d5f8d5f7a497a497a497a497a498d5f8d5f8d5f7a4970997141721f8d5f87b187b187b187b187b17d6d7d6f7d757e157e177e1d7ebb7ebd7ec37d6d7d6f7d757e157e177e1d7ebb7ebd7ec354bb8d5f643d651b6c834b016c85550d0003169800cb5e357c0cb5e357cc5a6d90a6341643d651b,0x5beb1abf1abe2fd31abe5beacca2cc9a2f3a2f3a2f3a2f3a7e06198b1943404d198b198b664d664d194341951943664d666566653f033f03404d6651665117a3179d1db317a317a3179d179d1db3419562d37a49665d23e5665d3eb713b759c55970cfadda6a5982c6de4fadc6b45b0b4fadd997506950655065400000000000fa4c07d2a01f4d801f5280fa9c03ead8d5f1133400256c495f78d5f6c8308f948f94f744f355e924000000041b10000000083620000000106dc0000000000000000000000000000000000000007d7e7d7e0faf4faf41f5b9f5b800000007d6e03eff001f818fc1400fadcfc2c7d2200fa4c00003eb701f52a0248010134809e0080aa3e91000001f5b803eb71f5b8419520cb87d7a01f5ba0ce8fbfc0f4927a493f033d249e9250134f4927a494195876387637a557a557a497a497a49876387637a557a557a497a497a49876387637a4941b17a497a497a497a49665141b17a497a494edb7a497a496c3366514edb4edb4edb3eb74edd66517ecf3eb74edb8d5f7ecf8d5f8d5f8d5f8d5f4edb41b187b12f312e3566532f3166532e3527c38d5f144114416659154716431547164315471643154702357c000000002c862a8e28d2ccb2cca6cca2ccb2cca6cca2ccb2cca6cca2ccb2cca6cca2ccb2cca6cca2ccb2cca6cca228aac5a62c862a8e28d2ccb2cca6cca2ccb2cca6cca2ccb2cca6cca2ccb2cca6cca2ccb2cca6cca2ccb2cca6cca228aa3552354e3552354e3552354e3552354eccb2cca6cca206e846e859965994d9944332c8dbbb3298dbbb32881af91af96659665366510ccb2359ecca6359ecca2d90ad90ad9060332cb329b328b1699b215b20c01b215b20c0001b215b20e357c0016b3c0016b3c18c058c1d8c2418c058c1d2ccd8c252ce40000011abf1abed90b1abe6c8300066598d5f62d30000000000963562d3008d5f44cd46af8b21c6af8aa3c6afc6af8b21c6af8aa3c6afb1699f149ef29e749d628758a06e521b948011abe,0x21ec61ec61ec400000000000012bfd2bfc000000004aff0257f92bfd2bfc0000004aff0257f92bfd2bfc04b014b0112c052c058b4d06c4000000004aff0257f92bfd2bfc0000004aff0257f92bfd2bfc04b014b0112c052c058b4d163c0000012bfc12bfc0960262d362d34aff18b4d8b4d2bfc000960262d362d34aff18b4d8b4d2bfd2c052c052c052c04000000000000257f92bfd2bfc000000000257f92bfd2bfc0000004aff0257f92bfd2bfc096024b014b0118b4d8b4d8b4d06c4000000000257f92bfd2bfc0000004aff0257f92bfd2bfc096024b014b0118b4d8b4d8b4d163c0000004aff0257f92bfd2bfc096024b014b0118b4d8b4d8b4d208c00316998b4d8b4d2a9d2c052c052c058b4d9944948c909d8b4c8e058b4c884c87a485ac850483f483bc948c909d8b4c8e058b4c884c87a485ac850483f483bd8b4d8b4d8b4d8b4d8b4d8b4d8b4d8b4d8b4c8f9c8f948f9c8f958b4de924590c590c590c551c551c551c51a451a451a4515451545154590c590c590c590c590c590c551c551c551c551c551c551c51a451a451a451545154515451a451a451a4515451545154590c590c590c590c590c590c979c979c979c551c551c551c551c551c551c93ac93ac93ac51a451a451a451545154515451a451a451a45154515451549034903490348fe48fe58b4c8fe4590c590c590c979c979c979c979c979c979c551c551c551c93ac93ac93ac93ac93ac93ac51a451a451a45154515451549034903490348fe48fe48fe49034903490348fe48fe48fe4590c590c590c590c590c590c979c979c979c551c551c551c551c551c551c93ac93ac93ac51a451a451a451545154515451a451a451a45154515451549034903490348fe48fe58b4c8fe4590c590c590c979c979c979c979c979c979c551c551c551c93ac93ac93ac93ac93ac93ac51a451a451a45154515451549034903490348fe48fe48fe49034903490348fe48fe48fe58b4d8b4d8b4d8b4d8b4d8b4d8b4d8b4d8b4c000000000979c93ac90348fe4979d3b8d3b7493ad3b8d3b7490348fe490348fe53b8d3b753b8d3b74979d3b8d3b7493ad3b8d3b7490348fe490348fe53b8d3b753b8d3b74979d3b8d3b7493ad3b8d3b740002357c0af30008d5f02bcc11abe08d5f00af3000000000046afa77180000000000000000000000000000000000000000000158b95434aa1e00144195434aa1e562e51064eea4e5a5b36fd76d856562e5106374236eefd76f49210020ffe10020ffe10020ffe836202d602d602d602460246024601f201f201f2836202d602d602d602460246024601f201f201f2836202d602d602d602460246024601f201f201f28362f4929f46f492a46ef492a9770ec6aa1eaa1e02a87811abe9db69dba9dc6745e6d2666ce8362d9064f26a96a15e6a98ea98a15e69db6cca2cca29db2160a16069db2cca283620ff2cca24ed954b50bfd07f90bd34ed90ae70b550b2b8d5f0b83550d512d0c2b0b830c2b4f9d0af30b834f9d0bfd0bd30b550b2b0845084527c94edb4edd4edb4edd4ee367134edb4edd4edb4edd4ee34ee37a491a978d5f54b562d38d5f54b562d38d5f54b51a9f1a9d54b562d354df54df1a9f1a9d665166537a4962d354b554df69a77ecf54b5512b62ff7ecf66537a5b54b527bd27bf2b79550d550f07f90bc727bf07f90b1f27bf3f053dd13dd13dd13dd13cd53cd53cd53cd52df34ee366532f312e358d5f2df52df32df52df37d757e1d7ecd62d34ed94edb2fa927bf0bc72ead27bf0b1f4ed94edb4edb7ec37ec37ec38765,0x2357ccb76357ccb74cb5e357ccb74cb5c00196e996b80cb74cb5ccb74cb5c32dd32d7020d89d179d179d179d179d179d179b499b499b499b499b499b4999b399b399b399b399b399b3c6af9d179d179d179d179d179d179b499b499b499b499b499b4999b399b399b399b399b399b39d179b4999b39d179b4999b380000000043d8807b8131c3d8807bc3d8807b81318131c3d8807bc3d8807b8131807b813181318131c3d8c3d88131807b81318131c3d8c3d88131807b81318131807bc6afc6afc6afc6af9b499b499b499b4999b399909971996e996b99b399909971996e996b99b399b3999099909971996e996b9971996e996b9b499b499b499b499b499b4999b399909971996e996b99b399b3999099909971996e996b9971996e996b99b399b3999099909971996e996b9971996e996b99b399909971996e996bc6afc3d8c6afc6afc3d8c3d8ad1dad1dad1dad1dad1dad1dad1dad1dad1dad1db641b641b641ad1dad1db641b641b641b641c6afc3d8c6afc6afc6afc6afc6afc6af800011abf0f631abf1abf0f630f6200aa8e55470046afc3d8c3d8c3d8aaa3aaa6c3d8c3d8c3d8c3d8c3d8c3d8c3d8c3d8c3d8c3d8c3d8c3d8c3d8c3d8c3d8c3d8c3d8c3d888d5f87b187b1,0x167c4167c459f159f1000000000000000000000000167c4167c459f159f10008d5f2357e357d67c48d5f8d5f59f18d5f59f159f1000000000000000000000000167c4167c459f159f10008d5f2357e357d67c48d5f8d5f59f18d5f59f159f1008d5f46afc6af88d5f46afc6afa357e357e357c02357d1abf1abe2357d1abf1abe8d5f8d5f8d5f0000167c4167c459f159f10008d5f2357e357d67c48d5f8d5f59f18d5f59f159f10008d5f2357e357d67c48d5f8d5f59f18d5f59f159f100000000000000000000000000000000000002357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357e357c000000000000002357e357e357e357e357e357e357e357e357e357ce8bce8bce8bce8bce8bce8bce8bce8bcda4cda4cda4cda4cda4cda4cda4cda4ccd9ccd9ccc84cc84cd9ccd9ccc84cc84cd9ccd9ccd9ccd9ccc84cc84cc84cc84e8bce8bce8bce8bce8bce8bce8bce8bce8bce8bce8bce8bcda4cda4cda4cda4cda4cda4cda4cda4cda4cda4cda4cda4ccd9ccd9ccc84cc84cd9ccd9ccd9ccd9ccc84cc84cc84cc84cd9ccd9ccd9ccd9ccc84cc84cc84cc84cd9ccd9ccc84cc84e8bce8bce8bce8bce8bce8bce8bce8bce8bce8bce8bce8bcda4cda4cda4cda4cda4cda4cda4cda4cda4cda4cda4cda4ccd9ccd9ccc84cc84cd9ccd9ccd9ccd9ccc84cc84cc84cc84cd9ccd9ccd9ccd9ccc84cc84cc84cc84cd9ccd9ccc84cc84e8bce8bce8bce8bce8bce8bce8bce8bcda4cda4cda4cda4cda4cda4cda4cda4ccd9ccd9ccd9ccd9ccc84cc84cc84cc84cd9ccd9ccc84cc84cd9ccd9ccc84cc85b215b20db215b20e357e357db215b20e357db215b20e357d06c5b215b20e357e357d06c5b215b20e357e357e357e357e357db215b20db215b20e357d06c506c506c506c506c506c506c506c506c506c506c6357c0005ad100106c42d68ad68ad67a0d88000e2a671536c556c556c2b715b71557153715b7155715323b723b76c2b715b7155238d71536c2b6c2b5acf5acf5ad1715b715571531db31dbb1db51db31ba11ba171531db31dbb1db51db3715b1b7771551b7771531db31dbb1db51db31af91af971531db31dbb1db51db3715b1acf71551acf71531a978d5f8d5f8d5f8d5f8d5f8d5f8d5f8d5f41b11dbb1db51db31dbb1db51db31a971a978d5f8d5f8d5f8d5f41b1000033b532cb33b532cb554155478d5f8d5f8d5f8d5f008d5f8d5f8d5f33b532cb554155478d5f8d5f8d5f8d5f8d5f8d5f8d5f8d5f8d5f41b13a2f3a2f3a2f3a2f3a2f3a2f3693369336933693369336938d5f3a2f3a2f3a2f3a2f3a2f3a2f3693369336933693369336933eb74439448141b1049b87b1035187b14edb0277049b049b87b10351035187b1588f027702778d5f404d5a3744ed87b187b100f787b187b187b100f787b18d5f8d5f026b026987b100f7026b87b100f702694efb87b187b100f787b187b100f78d5f8d5f026b0269026b02698d5f8d5f026b026987b100f7026b87b100f70269595741b16c556c556c556c55],
   10,
   12,
   #[0x7907707207106e06706305f05d05d05505104b04a04604104003903303102c02802602401801301000e00b00a006000,0xfe0f70f20ec0e90e60e20dd0d90d40cf0cd0ca0c00bf0bf0bd0b70b00a60a50a309c09a09609208e08a08508207f07e,0x17f17a17317016b16616115f15c15b15815314f14c14813813312e12712312111c11811511010d108108108107102100,0x1f51f01ef1eb1e21df1dc1d81d71d31ce1c91c61c41bf1ba1b91b61b41b01ad1ac1a61a019e19519018e189186184182,0x27627026e26926326125e25d25a25624f24c24924523f23d23b23623122e22a22722321f21921220f2082042011ff1fa,0x2e62e22db2d32d22cb2c92c52c22c02bb2b92b72b52b12aa2a72a22a029d29b29929429028d28928428027e27c27a277,0x36136035a35935434c34b34734133c33833533333132a32131f31e31d31831330f30c3033002fd2fc2fb2f82f12ef2e9,0x3e43df3d93d53d03cc3cb3c63c13bb3b63b43ae3ab3a83a539f39c39839338d38a38738238137f37d37737537236d366,0x46646145f45845845444e44844443d43a43843643142c42642442041d41841541240d4084064023f93f43f13ee3eb3e7,0x4e14df4de4db4d94d74d34d04cb4c64c24bb4b84b34b14ae4ab4a74a44a149c49b49649349048d48848447d47747346a,0x55555254e54854754554254253c53653253253253152e52b52652352251b51651250f5085024fd4fa4f74f64f34ed4ea,0x5c45be5b65b35b05ad5a95a55a45a159e59d59659559058a58658157f57f57c57857657557456e56c56556055c55c55a,0x63563362f62a62662462161f61e61c61861461261160c60b6086015fe5fa5f95f75f25ea5e35e15de5da5d05ce5ca5c9,0x6ad6a96a269c69769368c68668468267c67967667267267066f66f66866165d65c65765665465064d64864563f63e639,0x71271070d70b7057016ff6ff6fa6f76f76f36f06ec6e76e56e16e06de6dc6d96d46cc6c86c66be6bd6bb6b86b16b06b0,0x77d77b77877677276f76e76976475e75975675375074e74b74874574274174073b73372f72f72d72872572071c719719,0x7e47df7db7da7d77d57d57d07cc7cb7c97c77c67c47be7bc7ba7b57b47b37ad7aa7a77a279779679379179178d78277e,0x84f84e84984483f83883783282e82d82882081a81981681381180d8098068048017fd7fc7f87f77f77f27f07ed7ec7e7,0x8bf8b98b48ac8ab8a78a78a289e89c89a89889388c88888388187d87887687387187086d86a86486285d85a856856852,0x93092e92c92992492091d91991591491291090a9079018fd8fc8f78f58f18ee8e68e38e08de8db8d78d38ce8c98c68c4,0x9ad9aa9a299f99a99999699098e98798498297e97897496e96b96796295b95895595595195094d94b94a946943941939,0xa2ba28a26a23a20a1ca14a0ea07a019fe9fa9f79f49ed9e89e59df9dd9dc9d99d99d89d79d19cb9c99c79c19bc9b99b3,0xa8ea8ca87a83a7fa7da7ca7aa76a76a74a6fa6da68a65a64a61a5ba58a53a51a4ea49a47a45a42a3da3ba38a33a32a2f,0xafeafdaf8af4af2aefaeeae8ae3ae0adcad4acfacdaccacaac8ac4abfabaab7ab4aafaadaacaa9aa3aa0a9aa96a95a91,0xb7ab78b77b76b74b72b71b6db66b62b5bb53b52b45b45b42b3db38b36b30b2eb2bb29b24b21b18b18b18b0db07b03b02,0xbefbebbe8be3be0bdbbd7bd6bd3bd1bccbcbbc5bc1bbfbbdbb9bb6bb0badbadba8ba3b98b95b92b8eb8db8bb8ab85b7f,0xc63c61c5cc5ac5ac56c55c50c4ec4bc4ac46c42c3fc3bc37c31c2bc22c1cc17c15c14c0fc0cc06c03c02c00bfdbfbbf2,0xcd9cd5cd2cd2ccecc7cc3cbbcb7cb2caecadcacca9ca7ca5ca4c9fc9bc99c91c8dc8ac88c85c83c7cc75c71c6ec69c69,0xd63d62d5fd5dd5ad57d55d52d4bd48d3fd3dd3ad32d2fd29d28d23d20d1dd19d15d12d0cd07d05cf6cf3ce9ce6cdecdc,0xddadd9dd7dd4dd0dccdcadc5dc3dc1dbfdb8db7db1daddabda4da0d9ed9ad95d92d90d8cd87d84d81d7bd7ad76d73d66,0xe68e65e62e5ce58e55e50e45e40e3be39e2ee29e28e23e20e1fe1ce13e10e0ae08e01dfbdf6df6df5df0deade9de5de1,0xed0eccec9ec9ec7ec4ec2ec1ebbeb7eb3eb1eafeabea4e9fe9ce99e94e91e8ee8ae84e82e7de7be79e77e76e73e6fe6b,0xed4],
   #[0xc266ffce8bb85e190c4806be9aa4ef51079caecf9069f766f72088e3d189bf23f12707da52abb23e8d1d19d48e7432409435fe70956900ca1491cc1ae05a4fc0c791058fe0a310b5ab3e502b200f2bbdd792713e22bd47b4,0x4b37445bca207edf687a242a60b0677b1714640d0c129e6d5e1185d4ed9fb611d775c07b33d943ee4b2cce8441a994af8875721282427bd32b14597abda17d8c22a5024c600906adce6946b89f70b9a116e6551ebb756a49,0xd8c9956ae859f7182dce721369f7489e4f1d53cb6494e44f3bc716394c430509407b12dfd817707c3fd9ac4d9fe9b67fa6798e2e3be8a7a1d3bcdb9c873a7d83746d0a8262a7006d9355bddbbe35eba52c42d72cce872a15,0x1f86cecc346673aed6bb84252390291b928812fe7ab54d4ef996d919b20f0dd7f1af099c921362dab72e5bff2c2dc53a4037f767d919b6b1253e2d5ff6d50aaa140d1b46802cb4ea7d42b7627f08082c3bd83d2e24d97841,0x2a587616311c288e73d18f43ca01c11c7fa2fdfc3959d8a2c81631a5e2f2184b0bb3d9c4f71bf09da582768dd58591850cfa2b1b8bb9d1b09dff3d389b775f6b6b507215bc325645648344ddc848223488368735d77de3b4,0xa1723f54deebd12207ee7be3394157ab05869a4766f15ac83d6fe7a3a378b7abf325ef6d78b5f7d56f2af071c4b405d591cd55abca3649f857a832481700fcdc030395461c32075af5030acec1f39cf3e7b617960cdf46ef,0x2599e1201d29082fbeae620870c6bfbcac0202ea1ca0bc1e328d75b385a28d72dbac34801bcc891a83be8619ce4230fcd06d7d6a454884ddda93e6119c2f01aebc019b23d7c48717e9709e44a417d286c63e9ba4bcc9f12c,0xf0370446b0cfbf04052b1941e7c7b490b825e0d453e7270321daeb78fa16bb153d138af9d92ad25af0c968f1baa1b94a549258968b621c7d64293d2f2094bba6fe89807957942cede7312e6b6f9c9c9e755d79ef3c60ca13,0xab7603c276bab976b26480473a4b979fc8287201702a431c41b53e46d8367cad627aee162f6852254d2822154475b19698006daf343bacb525413294c1691d85a07e7aca8a9bb972363efd06a8f1cb331b0592b8efeca3ac,0x44c10112e804422c1108a0440441100f044014110041a797a82ad72b28f9435d85888eb94e389c2ae31b9f500d406eb38549f7cb2a9a2f1a3c3c68e9761ba7a6631b14d0809c27f99a1acb4bd004ecfe03836c8c9d8ee87,0xac3348beec03933f97a38f1289f55f9c5885f01d104c50b97542e3e50b8da41c8eb2056f9de71dfe803e19c30a2427f3cc3631dbae914d9cb641d28a47a1338462fe3898b42061004502c113f2044f0c113a6044db7c2305,0x7444713ba9af35dce7c5f76f4c4a0b2d444ae68c2a5b92d9d42b66f538f64440b975015cfebee5b93596e4d52a38742bd113331c9e07c63e8097d6d0980e7cc219ddcc59dd341a1fdfa05b5b09042b8b4982d5b8aa771e3a,0x9d393f0540ade3a8712a95b069b2d75652113ec8441226cfe5ce1415b84c21db2e5222f5423dfe786e94403ec0ef00717eb156af1b38dc771ccdf53c1a8419a4a92ea561d41245f73f2d32f6691826b7ab1143fe98ea6541,0x5c44cc75dde396eebfa238f802679e04d3c028ec58e55b12b16b22eb66c4d417ec142824fe8e65a99db4b23652b98e35dccb2c62f485f4753b0cb7e2d6f0d912b3554aca31a80eaa5f0dbddbb8aa593711513c4542f490b7,0xc55399cdd5e4871e98d232b5f5c28bd4c984ea37021a3f8a651286c8497502f2dd0f40912ed8c08acb166a50c0a32b6a2af3532319793ce487bf9e16b9fc0e5939053822bd3b84792641a7058b1732e2e2a1adfa0de0181d,0xa3881a72d3c475cdd1d723475c8ad5603deb806a15795a945bae4c750cad711a876b1f08da60921140063464a01c30d279bf54c666725f3ac03295e8fb06e8d5660e7196b9d64998711661c450870ff89f1a9acebef87548,0x2a96c1b8dcbc9b552329f4fe18a90f3717f00ba69a386d1cdbbf72e6d1c85c051e8413da5b031a87b308fd4d9e014eade9deba2317a50fb7130c84478b78d2878083d5f71d0d7c1aed63f1519421f95bf7700d5866890dd8,0xe1c104428509345bad096b97919e1be1a38b102adb1212255db293247b79b68b382c9172892b67806078d8eb8098cad66294c9833db14f92c0cad50262ed3b31f3178c835f19da926672f3c61a4ac8f43cc5a80a64be568f,0xb331ed3b0bd8a4a6a64daad22939ea691e8f87137d30ef675cc142461734264b773d6ddb89878259e36e677d09dd9dca8542ed8c1e72409735615c3e81b01e274ead7c3171ccc51141300d8ddbf3af38f0bbfd0dfed350e6,0x8e1f7021344709d0ef27122b13fc991869676dc2b8986158f469b69a1f8c7e0b9987ec28b6ad18f94afc13aa521c1a8863ade3ae57ec9da9e3d35a43e6d0814f6cc08eea6e26a91501786a64696e4bc50bd12d74bb6f7d03,0x7fa834115b8dd8cb689d2a9186ab5743372cbb1fbd3833e1d2482ab574803511bde230d5787d444d497600ba9f983cb3314220a585fd332971f2ae9b14c400754e5b11f929dc695771a327a473082512e0787a2d44a404eb,0x1e2c218d6c6299100cf31586485e0ec2dfbd021f66900983f47dac93bc9359ecc5261b99332598cc20be2e7d61db35876be1757e2283bc8d4e0a3504467f0005a85fa5d1df9ee5fade430d76585f464640180223af33f1a5,0x63a90436929c5e1958e31614c68eafb185c2a1570a7e5b6668cc8537e59c2a91cb8941bc23dbbe52f91f2a023f2157ff7e962976da3559ff120b286c5afcc9ba28d37c5add5164aa9d61be8a546aa5be94752c062d7c8747,0x1cf74b1fcad94710a4460bee2216d6ccc9be17b2a341c579f26c792ac580b9b390fd4b172a195e6c0225b1780805c34ea1968995685570d15389063cd4181a040b589c2ce5cab0fb6f497ce9e6048b5e501c1f4f9f9b7a46,0x8e20d885c078fc5f7c6b6206aa037d8a84153e5054d93f72a4863d6218d5b6c2d06ac8acc0a3bcd264e18387bd4ca29299db11113fe3081f6c771e94a8aa0c52446e8a50fdb14078e0a6d7b0afb2421ce0b967ae3f2f513f,0xb1de090940fa188dd970c0ea2ccd22a5f9e1b1f0e3392f97b75014c3082865dbdd9b2a9b2bdcef8b50f8393e7fa2c33b834ccd855775dff30cb159279c136e155d02156fa00b9ab49e0a44e77a8c0f6ce82263e079f14c7e,0xba2c70299c44fd916dc33d7c4838640e744026e4aeb57f31df534aa21927c960bc3afae22ce5403b83375dcffe26606e6845cd34baa1717f4612b393593247f7e7f91c475998a28fc9614b3460ae104ca72c02c88134bb82,0xd35e193e32988fdbf883dc1d236a4daa9cedcec27756855dbde16df38451ace2e2b2ba46af598ee8865ad01358e0243e5be8cb83bed06736bbb09248f1eb1235d0370d798e33264384260bbce5ae9ec3975eca3cdb577c,0x2942ba63ce9005e77c15d58a2e2bf86b3e7094e9b0812c368cbaa1bacdd8cb357eaf89d0b8d15306fb6c5a43e75a2e2d57f4655bab426b5fc919ff216cde76adb5957c12a292d6353ab2d4f811abdbc2782f56a57f910523,0x5466ed45922b593ca3d4cb9a43770981b3a5e8fdb6a0f6da719a26c97b6fb0a59d20a7e089907485dfb3b6aa1c569c6d3a72af6b240d31a697cbbde58c1346394c26b8a6c91b97d2be34945dbfeea882ac87ccc8d512e1af,0x1b0860da99c2ae497938e1a81ef25b22797879068b072c29a0896f37d55accba8b472623a07db2f8e68aa10560d0e6cd4164ccf9956338c8cdcf6eec9a31ece626882f914e2d095a0bb39e7ce035632c6284861d24e00a52,0x2da032c647d793e8e44d3fa8d70210d4ec01f71fad8e8a829cf4c4e9517a871ff231deefb3b9d20b9243aada39f5a9c53a95b94de3b1ea36afe74a5e16deb89f750644f3f648bff354db314237767f5e4825c5de89fd391,0xf9df296a4ccaa4e96f6e88617915efb5d4488a2b80dfbb74b6395b35b155112be35faed4a47dfff6f72dfb5e8055d2c634b96424044b241958a079282ea0599be153c16f694fb951d6b13749fefca41150329b6767ad9b94,0xe41283b22cf0f85d4aecbe222f3f9e6ca640b611c1a858ae6e8c0353f2d66768ce081eb6cd7648ec34a89b3b72e0fa4155ad4514b5136b35b87e34a8e6c18502836073c67c360934968c6272e2ce2d9aab6b939575b332de,0x4e4e829f6d3648f81923dc788da67a1d3fd07163401b6a6b8595936adc48ff700bcc2ed1e45e47b55b53c4de654b25e41e3ccb7cdfc756d79d165b28e96ca36830fca2c9737b24b980878cb1d9bfe3dcfc639f915d83e4a5,0xba2879e69c06343bb1dcf479dd2edb6948eceba8f2836485746fea763b3b023bb6c18732e3ae3119fcde47dea9988a7d6055f14bd7631b5f0957020795cedb475b6a66a957fa8569c7b2a4fbc18c597d364e9600ae053b3a,0x8aea5e478b491e2a5d7377ea96b0b7ddaa0b20075ad684eace292f97b73648763e3ad4672c9a1619fcb4164eac2ebee7af6a60cd5feb6e3021ff9132af3086f8d179bfb0f2eab98e70b34d01ecb0f9bc11ada2b2a9ee8a1f,0x5599d6265c748b553218e6400f0e8e6d12d3e3d52a127386c4aaf4a22b6e1e69ef60d5f098a127992ff668371940dbd01fade2f24848a078d8a1dce6c52300cb4717408befecd459ae475e07fd7e6164c835b1078500d29,0xdb10bf743fc579b81611c61b431cf6acdc0a5f9b9c25ce86f84ecfc2d64476577277450ce5cca06eaea918793f66b1fe98b8b2012875c0b48bd880d0b5fd9c8c64381dca5d66197b1b20fa593b0c14277412f61e8a81566b,0x724ffd083a3420d6c33561a29468794e460a92f6b9f7d899bab15c4cce5745779708dd3629d651c72c32bc23d5edeab881e69d4b707531e94e89a32ae5a7797838cce05ba8316b63cd646e13a1f889312819bbbc52536798,0xa75945c76368612a70f38851cb2e1fb3142aae4af5062bcc257c1f54a6dcf4626496884a5d06441312536981cb819f1c73199daee3b6891454090d293524a2c521037b77ea2e66a8b999a2e6656b036be7015bfa378fb557,0x4527af4e442a990eb220dea66818688ed0ade9bfd6ccff5af4a34cf9fa81f8c6f7a392adc02da0379cdbfb93d7a888d46826a276292795e9d85b37b468a2806435228a126e7b3404deff2905fa7940420d037ec3964166d5,0x5d69de504b3bf84d5bd0b2bf34027d30ebc2dd2b1a78c46936b19733d1f429cce8bd9e29c406d87ea64ac9466fa1f7673864ff334e4bdf0e1f0fa176a1018ac383b8f0f5ac7ed7fbc82388bb416d688671941d731075cc37,0x92825352882d6506f4035f55ae87117f587d1bdc926ffd61cd6e3132527b6915c79ebac3cb8384b10aed234f5a4709691c0fb2addd30611a74d657ba5c16de2149e53e266d34861cb85d9c7b0d502a716e5836209857204e,0x780832e10e1be1948cad341a2aa897a886da9d7ff69f0d5a6e6a634f25476c2d3fd8af18bbb891b2844df95cfd324d9d6fb765883e75d90dca3c801827e390da6ac2b36742d244e9b2f9e4b8c7b21cedbe6a5be827231788,0x8a50576f402d339830bd1cd32f3249b3e845b65043d2c6cbe344263e5a7bf969ecaac3b79cd81c4a45f0a709b63635688766482d5f1b3479e9d9af91dd51ca8ddc54c2df98482f0b186363c11549baa942dfefe1175b22d6,0x3ee452722359e253a7894d9e12fd67323f2ba71c7d3bb6238fc57f0f15fbe57664f152d7c54b458076f4b1938260a862446eb1dd6116c87b8b1f2509e2cc2d352dd66af54f7086600d4a6af4372a39af0f7557297f190572,0x5ee776a145a0b556c7b4276eaba260bb6a0bbdafd0510170ff0ae7012ac9d281ad1961c663953b369f46d99e0764b8dca1cfa163b884c6a1a1e900b8cd996a854dfe21342e8222f0c6da4614bec03ddb8dd08f55a73ae4c,0x2ec0e4c05be138b20405aa738c8d1cf52a322e6a7f85869fdd4860cbd8369306b11b6279fa92ff4bed80a937b5a89113ad5d0dc2e6173146cd87eaf98b9c605b291d8b4dd10c821eafa466b9220ed3cf25eee9959e5ad59,0xdd00e9eb4bc96f7e04daafc79985cc5e9d6caf3a16c9e85ae9455f049c1581bd496d8570537a74a5c1cb8027d2c085c2de040f46975a6b3c487d41019f36ff8a0843159b6a2247bd9f8ac3aa2e06b6b70b9aa1ccf0995c74,0x41dbb28767a5acf47e044d897a93e9d7a26f4aeb79facee6e9dae4d78b05dab34d0d72e62255e889571e30aa3677a97cca4bd9d859196dbb25910b701acc658d205da178aaa0a148c81cf3a9213de1118266d6acc85df31f,0x82e288da7cc5b1663eb38bf99b8a0738a2b082792da28cd6245f2ea4cf84c41ccb0eab49b26de7034b0e9065b538a48bea911ad150c9dbf19481a524890c7820213ec739488bb9f21e9e875a6021e5d92a11b60c43f5c7b5,0x5a669bd25a1a98ab32c208023a1bfaad3ee600b1f6eba5412a7391e04538ce93663284ddc7e06bf3362dbb8e55e249ff401620ccc6013856345be4c5fb1709392bfb3126d2110c9cb619f51100d9b2a80d2146aba8efd91a,0xbad542f20a415785f26d9bef0a567bdbd2ef48953aca64765dbd97c8c16d59c5a4db122c1c213c186cad424abe7acb68b54f4447c68ce10a3269ab5c5f651623ce19d8f0fc86a6f73265d289589e1896321f3e3a9334da36,0x574a496a1fcb99b2f953d5f1b198596fc6d531b3bccfc2a0c8608245d1c4f14300aff802389c60991c1014304050bbec1cf368153c102fb8eadabb4fd6153097428971b3461b7f697777d84dc5792edc20b488be9a9f8a27,0x890693bbab4725f1d9b71c269ab7ce24323eeab375f9cfd3236be1ea0f339618d1b5d78adfd218043fafc0f156edef473f0928f535503bdfb3d8ae381c80625e815f2b8116ef3e1a3444f72d1e9d711d57a3dd48d8f690f0,0xbc92c49d4b08387aba709f81629a5d5e5b4c20377e8d4eeba261a3a6516984246210916bbf11d0074a3241f7986c68595a3569198069f9a299599ad98b7a7726082f20d73c543745742c748dc242337228a10c3a67d86d3a,0x756e196e81fcd55f28304643c04b6fe9adbfa6423d8708f159cd78b434cdec831ce74a8f7aa8f872666e484992825e5cb5a7e5b7457d9358d49edd4ae9fcac7d1244886e805f889850a1afcdff1af41c4ea1d268de09c058,0x5fd0416d2c68c395f6ace76b71b783be5c1a38822c882e9844ba608f77756e55b9ac877a539d3e989f2bc17eba7a9ac4256cc2f347a7e22e035619b2f712b8248774e0b2980c2728bc7e21e92d9d5411592f4bbb1dadf839,0x9dc393d5dd0d54603b44b0ed1211fbb07495315954af5b47c2e9917977663ec3bd9181c593f5aaa56d448f91c43a5eee4b5768dff7967285ea7e82c14b06f343d8bca600ec5793c994e726538c2e8ada48f6895e3d5442c,0xa3700b9ebfd612eb77aa3969278e0e912995d3d3d6597107c7e8c1e045ffc58558e693fa0fbd51f98601ca4a2c27a8336433f43d372e66b238dc92d4724b4f921ce433e1483c7192755180a380c189255a12b84a039e771d,0xa2d724854f0d66fc839814f19f2f9b4f45bb0f770758f21d30d55cd9482a766e23cb1f8d04e61d1f08064b63db27840279c16ca752d984afd1acbc125f1abff019cc1290176dc5e5ce2b0cb1c491c57992112cd7b3f88ebd,0x6a8553fda424367ef4f3580d8483eeb3c582dffe785b6bc734cdd0dfacf11b5e7f13f7b291810bb59f74f18cd43b173eb06a65ff2ab3b09fe7a7b5800ab563b439153e82adb555da46fe438162f8b9ab9dcabf2681485942,0x10f37892c7f795d4e9ad8f4d38a247982a510ee0528175066345e3c23b6108ec556f6cdffd37a85b29f0f05c69b7ec75d1404a9c41611144fa0dfeacfbe49c57a2582cc0288ec81855274c92c2cbafd770a94cba993fc67c,0x8db54a5cc0fa0e4f69648eedc45d0e0e87f5240f1971c79bcbe0106c5ab553d3d3acc8644fa89f2a7c154e46c5b2d9dbbbd3340c1aaac7ffa48c2e8cdbe605b58dab7d947c493cc9a9bfa0c69d60a02bce46aae911d82dca,0x96451f6aa1cb09b4ac26d141cfb7803ca0bc72a9605f82236f8fe22efefe9dd7512a12eb921a75f336f1cc1ce7ad6e321d1631b7283aeac41983ea3c7014c79c10332933e3bda0f4766cd838c560e30b0687284d218f7334,0xc2c5e88b0eb8143733fbb155260f89322fd726205c4481ee987e50d1bb83ef08e891e277a24434318873e42099893b4fbcb589db6e159adf51ffd42847508c1f3da6aa6de6f8b4b6f6971b106eeefa7f13ad9be09eaf6223,0x3469d32887a868b4e77e8233b2b260ae4639f808c681f024af291eeb0ed5a079a0eb5610c08b78a1818275ec24e596be928d5df45bb74e8f1453352aa2533c2f8966ad09b6f2224ce44f4d00d8d43a382d650df32f6f863f,0xd2596cd20f2f684f15904821735d02571ef3817c70cd7ab1af67a7375a581d695f5f1d53bbc4a5b2aa7998c464ca9acd25ebe0757d01b45da3fd76894b4d0d6d341fbd706319b539de071c17af6c959942bdee32724b7d13,0x9e0d9d0ad3641a77a248d72c1c7cb071b614c7660a44491e7ec96633dd45e054e7f4f80ff2de392ef585a87016a1bdb13ab7a0c09e8003f8d64d0ac43a5ed9777842cc43d602a82fd5ff54845552113c5b1b0b236711fadd,0xb0aa9666729ea97075b540e34847c512990032b1c0c6194101c26ac2612570c487dc4b294ea62b4294cc757dbd1558ba37c257a2849e0760edcae4a170021f840a339e558e4e1df05eca83f020bce95a6a9ae585778e7422,0x5a30c33191b3f46d68902d7a239e018a3b061a2e31f218c11ca1bc7516c4781dd798e54af97cfc286dea12b76187eae4132726a0f7c80df59513764519e10261b1ab8245bfdd05161f515443d8070cadafc2a0c673d8b498,0xa7ecb499908d65db3e1d6d07726c0c968c20396dc9b82ca05cb26996699fc4365e26738daf66cc4b52859375f4399cc8d6753716cb0768bcc2cef30176da858068fe284d75d6d394d32fc33aab769bd8805b17fcdeff8d96,0x416d0ce3af749ea836280c7d0547220845ec1885becb2971a3d3b259a65fd0179ee05e26012b090c1488e03fd011a1a5445eb14bbac52cad64e7528ee8f90694bad4b5dc5d3b71416525d524968f3a781ce754be6fa5a562,0x71d8b130485ff5044413fa104bf4c7679ca091f0c038a32f52b5b1470870e8ec8737f1625f85976dedb7290ffe2057ec668dd460e47e3fbdd9077b749e975ee68ca81c2df02226e29f9dd8abd9a758ddd2730ec08293ec5d,0x7a225f3f23bdcf5d5b3101efc3edb30fa6cc3e64803451ba430b9e871e589c74b9e468c1787967d97a2ec5999cceedd9160642d484948fec00594cd17ead54b1049ed84d3a1ee915af59105b1be6916e2b174152b7d2071e,0x53afacd9e0a47565d914e58ec8a44f0a87e855a3d8da271ffaf45d219b70069d66138d244431067ca297b12855f3b4bbc4b873939d1beabe6ead31956d3179db42a8c48025f4d0e739fabb670b1430c8f56ee953b19a0bae,0x3c30213a73dc85385901487be5c3715fb13cb7033cbc0e9d057a5b2520a905b0c3ac829531c94dcb1c6668b346dfdd0c59b1ccfbd4ccf798eac6b886df935e358c97736e03d45889b532bb522c7f0741f619917f99352d26,0x4b54c84ccf25660fcba17ca4e021e67119101b1c3dfd66739648b7595aa104ba595be5e8195cea6407479d1baeeb792f2bf58c6ee460c215c24ad456a47cdf9349e27200500da03d39e820e6dbde55ecbd2859681c38de79,0x75b5daf059604fadad4dd4c4db876900797db5e604f775425a2cd6f8de5e48462f8837a46ad423421abf2769b41950b641e2d8c1fb8bd0d8a2738274ae059d00c1854476a27acd53e828034d5cf8acd5409944963c9cf657,0x47f0e2fda72d9c38de30b66f33bf00bb3a62c9e287c8c01d09c73c8d087267b063f0743d66a612b1ae2d2434354d426e1408efb1265c7d3c6a7814a293e1c6b044cdcc8e3570dfc7b35de9b474114e6da629e6cc51a62ebe,0xb92832518aa24006092cda2bd4dc34e698c37772f75c5f37c45acc161296be74a2700d151fe97cf790230d7cc48462dfc1f241e06d661cd2823638b1f97c64b070a65036c2f6d2ed6ad8241ae5c1637d3dbb2e64f5f0b242,0x671630cf3eca48ea5d903672004e74db9827210606fa63a77f4060a0fd689f854ec4452a0cdb5eab14d68c62f3ee37e698ad3dd5cc53baf549a47e1503140087476f5208752f12676c0b3aed23afadb0573a4cc390618aa1,0xb4c9d97493165d6537c1ad68a324d830d4d3639e5b4c7a6a1bc35818ca5e1b92c387334e0b8ea6a98126f2508348d15babe22929981e5c8ce04cfe4bb564cdba010927b0a7018bac5dec3f8c52fcb9d00cc59075544a867b,0xd079d9a6b44da1a3bb75263e89a98a1613877db01d85d875bb28cb344893ec19478b98cd785cbbf126964ac6c328caf89194d6e1c09845766e73f9b290e9bd04222d6ec10a3ed685f1dc3307038acc2b88eaca255e88e475,0x429804ebc869a719d258e06ddd89c6449e2391d128b68d5ef46a96ae7ce5e7b2d91121afb07998bd20e111318a8330f7db17b6902bedf544adc0a17a51c078a76db256b540edb17f49cfda6735699c81338231c8e66d90ad,0xa1fa2f3dac3f259321e251be73ac2bc0e0af0342bc0c0af02c2bc0ad661ed167158efb36a7cb750eea6f1b15565aca3585c2381e9c1489cf1a8ee947ef2495f441fddd79c022d792cb2c68fb00127711fecaf317015dba96,0x12483308d4828bdff5b6b332295708578e9f4ee10acab6811d5880b71ee452343b2b502ff95382679cdc644100b13417dd5e36da52d721e342942be6d524589570567b0ba1d94954d67b56324f1c562dfd10db22b8bf47d,0xe8e2067b84f51df91474579e4f254730651cbfd0e0888433bbe2abd61937710461c4109f103f6c40fd26b3d0618e5b1036ea5473ab7ec2b572ec9c9ff8e94ef5b51b7c53a94bb9ea669c2338d8a8defc7356001facf7b94b,0x3729982b89563823e70e93b3f1bdca80f3994a19a221d83187295a85f792714d278cef24478c3b19e03cc5f3f518037243d75b8857eb26d76aa26804f68008a22ebf13380ac172db05c5a6f1fbb3b522387b77d899833de1,0xd57aedf3bdc68a82c11a2054245a7e3b64b584feca3c5ef63b7a3f0fe025774e0a2889761d190b3131cebd3be28d79084e881f54317bab595b37f44cdfd1295715adfc4237f0f83dc304a53b68a476233104b6b79303af3,0x63c1eca7c118116d20441c811053c41dd077692a3bec5a6d9d176b1fe9ba29e6abd9fabbba39f1bae0d91e24935d837451569c5ec1de6cc1672a3e8c67ad18deb36ccc4883f41ebcc7aae81779085be00749cfb311b546ed,0xd620635f6a1d61a6b183da090f03520efa48381270d34fabe03c72f500ae4ede04ccaa89d53017fafd20d49235cc3109278fe35a87ad0876f138cdc903f9be4576b0b1d0758417204c06bb3d88b86322195fd948fa86436a,0xf9cd4c81cd652b22779b0254dccbb6436ed80af84df415325431ba499f13e90c0984a7363f692ac11f3501dc9cca507a210bc02757953f17d4d4353fb0d4fdd951d4a53772826d42c8e79800bf2680f5a5e15fcf1ab58a8a,0xc16355595d3c1523414273c001da40d4f9c731a579a38fc80495a08cd168386577c0429f71c28726f1309ea0ca671e675c8688623d00b0cd555789d5bb3737c0e8d9f5a35b4083a8a5e126ebe2c46e07028ddda4b87054db,0x83ebc35d6460a043ad3ca5bc4b22b4e184eb52f79c9e37eea2df72b549327ab2905d854951144af187dc23dd7081405de42fd3718a975a0a141719eb403ad1d59a7b2b27b96b99e95e11ab253e9d8988c2a0b00db9ee2203,0x65e5b35a454a7109a9c421cc34be8bbb95b9ce56e725f15b0e386a6b84d45242d2a66921b92886105a402110e78037ea8effde08832072e737c0bfcba766e317b75f5913f2e13c66b60492f578c1151ffcafddcf7ad26972,0x1755d6ca996f95c3c3528790c80b869d21226c38d6736a9018d8ed2d9ecf50f5e3d64e72c222a1884ab59aa3211746f44f5934d483e127aa41824bdf962327178b647326d5cc9a4695eaa8d5a520d2fb8415974b6560aa8c,0x4dea42b69517723e1fb697f67685f7c634a30842ab8b87e56a12902408d1e5bd828723b1d86f5c3d1c9cc17fd4152ff84a3415b638343c89826863db389779f5537f880b95a52b26db725029184093b89f47902368362827,0x2164ebfb5efc01635d138ce137b591aeb909f871d6127689f9ec1f4ab85b1daafa6a24abd43eb0c84e7accfd926f14ec23177f6bf1caac715ddac776627cf78bdc1b6620ad875ab22d344d10d6b8c179d2ea265ae2296b8f,0x2696ff69ae6f30cf39c32f1b43db6ec48767075f1d73b3661cd5819ebdf1376521aa9213e14651389c27abd15e22b7108050a9f3ab29611fe0c3436e496defa845bec76553329260120a14bd44d5b1e640e8c662d26959d5,0xba50a3b72e0d1859e961244bc039fbd0438b142f3107bbc36c63b304debfa3c8267b1b8c8d30f32305adfc044ed7d78254d33b04c20a2f9871e07a84d7c8cf8024d4dd4dd99088f8d979a4d400fcb8e7e5b90116bb30e7a4,0xc34cef0d23e7e6914348fa9a1362a6393e74cc585a988566337788be4587805c3941c5949a0f334acc902a9f336304ee40ead300c08910b31b3acc6c0b31afc7036fb041f25cd864debf1a45bd0ed23267d8a8e25579f542,0xb870d2e1c33b1a896fa8fded62c6e1899b86259aa7d7b19060040232524d094933250225bed3d1a33e83cc851c7055b4b6870a578567596d1cfbda5ccfc150dc5acedde2ac9f728a173ecaeac092244c447e7dbdd79be491,0x63b6d07f7941b9447d4c1417a765d385124e101a4b28cea63b60969d8258e97e0ba5f823b9930db35c78fd3289ed2a4296e3d55a29e245e13a552dc703314c1403846b4479fbea5ebd71ae1df7b876f2e1dbab87116e1c3a,0xfad6bff9d7e1b90c5f2a4fe62654417b2b5757f67c99a330be5bacc3a69614f47a490bad242e7122642bc58ab0850ac6b101f6b22c55b76e8b8d85241b9c33a982bab12d369492f991fd2ec2b31605a2cfb04e762428e134,0xa818d40aec8f46eed50d57b1f0b2f07714579121ab7e8be27a9ebc2600de47dcc96af246f0bd28d79b8afcffd5730947a57d96780c97852ec4e914777185307ec3c5aa7b4c32e5a4eb8ce7ac92e6afe105a2c41688c57945,0x2ebc92e55bd354232034843c7fbb046cc4de1b0a698c893a233372f62435d986363462affb22f89cebe2738f89c9be2724f89b43e26cff89b0be26c1f8990be2640760f2fd938e44b47435aee345e4129def16f8383f948,0xe1f9e2c5456aa9e6a6469381d6b6f0359a7b51a95c69c5cf88592fc778b9a6eec715967cc225da1b568837cd6376754584b89dcd24a2a71ef575b9582e053ccfa37d0a45aa136a72e1371d41a6477a6f136fda946b2d2e3d,0xf2496fc8cdd57727d5ec8ab3a9472d9a9ae56ec4019d2510ca0483bd99bfd4f3b553cec94f3b13e89d53be80e2b8d5c43aff1c345fb8d096d0666c9bc9b26a1037d89b1cb0cf29c5cc7c15004358261a656c4995ad4882fa,0x1a27380f89a275c351e63ce70ff57f10a34e1a4fdd248f4126c7c19fba91c2c807a2a5ec6a7a193045a9d0cb13f8c2b4b2172640681298b66c394a12d40389ef1891bed3c7561edef87a21ad51385d1166b3feac81e14398,0x29aa9334a9d585fa1f64ed0b8c2f9fe2fd36c5b21330aac8f06f19cea8e5077e0d1df824e2ac10967054133f94fac431a5d322627277dacd9f26bc2bdaf5d94edd6982f235705ca0883411c88875185c8d5538044efd4e98,0x1b5b7fc25dce6d2b5a719e4dfa5339de80e366894c2b051c09c86ae10193cd939285cc8298c22a65c133f429d9ad565eaf1e6e6df9b9a7759989fc029e027cb8e50c1e240c3982133db950a62712d7c67b51c4f4b7ecbc73,0x6eb945f4e2e39e63f2b8a0759e3891e26ffa0f644dd3cf2fdb3cbf1cf2fc33cbef232f5f3ca6ea2dc2b4e50e87046bb90a2c2df17592b416879851122fd03b1d8028e43921c6c5711c8cc7016d4002196fb5cbee6e683708,0xf698ed835b6b0505d3410229ec0451977f8e4e1a310d783abd62425de5013b3d4ec0ea075e8628b54f0d94a7a1b734c5c6472226ffb8019c18910d5907c14a9644c5a147a70c05538000177c96b270f8664b86dcba5b7077,0xff988e2555f698983670e2ca01d2a69d6f30539151da2ec6e1087ed7c61df5062ef31673a998db05b594761bcb52dba0cb2386c8ce18be5f564bc0d413132d47e1f991fa59e9da5299d181fe20344d317112e33b84a9a7d9,0xc4a7d36886b29d02891559e38955b7b8a254ce6dea8d06f85c8b51e9ac14ce9375c60babd3254cc4875ea8d5392be020850c31b137c65c966bdca8cf08385100cea4ad974dd613bd8d69d00e43f9921da252af9f95637bb,0x55d6a9d92d10b0795251b13c4071ca7d25e994de34b28089a107a18629ea0146b483cd947dc1a8ea89ae8be0d11fb883dc3eedfeb865badf4e7643ebae0e9f374a791ee8f374974d14d84760c4b6b5d36fd6008331c6c441,0xc33b460ca12f59602b62541278d100cf3402cad2a778aa2080c45e0470fb9c090e9922e596c7586ed02b80c50455157b507e755cf49a2d]⟩

private def level17 : Level :=
  ⟨1235,
   28,
   #[0x98a006b982106b0a850680a0506808a50689940060a109051988404e98c0047d0c0041d08204198c003ec10503dc10303dc01303d954002f934002f850502f8b4002e8a4802cc610026d10101d050a0140066011033000fe03000703c000518c00040c600040630004cc00003c006003,0x87010efc6100e7a0580ddc8810dcc5100c8a9100bd45280bd44a80bdc0a80bca8880bc04290bac9080b0e2080af2e000ad2a410adc00b0a7c21408e20a3089154108913500890d4108913500870a05087c418085e005084e401083e005083d300080c308080c28107ec0a107eb300076,0x52515c012615c00f015c050615a00f015ae12015601a815004aa134048e134469013301a812404a812305a212201ac12201a8122012c122012a1220129122c130114c121114c0b011400a510fa51010cc0c810a80950f81a480f819480f8c8900f4c8810f4e8080f2e8100f1e8080f0,0xd1401b1d1001b1f1001b0f0081b0d1201b044051b001261aee0101a900aa1a992501a7d4101a1d1401a1d4081a0c1281a0c0981990487199018e199008f19988a1198888919888831982701197c08c195c058195a320192c092188c092187c08c186041317ba23016fe10215d701215c,0x800e1c655011c451011c404871c400871c4840e1c380861c3800e1c3a02a1bf62281bf52281bf51281bf51051bf80a21beb0071bbb0231ba80a31bad0281b7d0081b753041b751051b743051b741051b704871b751051b644051b6f0011b5d1201b581611b580e81b401a51b2f0011b1,0xf001f50c301f5c00c1f4c3001efc0031ef48031ef0c301efc0c01ecc0031ec84c01e8840c1e80c301e781281e204aa1e204871e284421e100a51e195041e084051e094281de94081de91281de85281de84281de81281de04851de840a1dd81281dd81221dd41231dbf0101d1c0a81cb,0x9a8023c98c023bc00523a98c023ad140238954023894502388032238c184233c90222bca8022ac88222ae3002254288223b050221c280220c083220805221854c021840a421840a121714d0217c150211c940210c00320344c0203500c1ff9b001fd840c1f5800d1f5800c1f51b001f5,0xe0c026fe02826fc88226b8a8026a801c269c502264c902263468225f970025ec50225bc10a25bc48225ac18225a840b255801b255800725517402551452255042b255c103254c00b254970024bb280248c502246c103246ab00243881224314c0243aa8024214d0240d28023f003323e,0xcb002aaca102aaab002aa88382aa882a2aa88122aab1042a7a10c2a7cb002a39b002a3e3002a2cb002a2a0052a29b002a29a102a2cb002a1a0052a19b002a1b30029f970029f945029f3184299970028ca680285e280284aa8027ecb0027b9b0027b9a8027a994027798c02758cc0270,0x968033394c0333d28033298c0332b30032cc10532ab280326b08432630c0322b280312b0c03110f003049300303e300300d3002f6cb002ed99042eb1b002e80c302e8a7002e70c502dea6802bfa7002bcc6102b6c6102b3c4302b396102b397002b196102b194502b184122b188122ac,0x842836b440a36a603036797003659608365860a36589053598815359c01534c9608344b300341c00733f844833e803233e803233da94033ca90433c805833c28c433b18c433b003a33bd30033ad00533a9b0033ac0053399a80339c005337d0843359a8033598843359a803339884333,0xa0053a8a0053a7c9403a599043a5a0053a492803a4e30039c9b0039a990439a890539a888539a8f0038ca88438ba90438aa88438acb00388e300387ca80383c88437fca8037e8cc0379a904378a904377ca80375c8c0375e30037390c036e8b0036e060a36e90c036c844a36c90c036b,0x804d42f803242d814442c8032426802d4268849422804d42280b4420c105416c03241689403f680c83f480153f4800b3f4c3003f300cc3f2802c3e32a803e3e1043e2a0153dcb0823d0c2803cbc0303c8005a3c384483af82823afa0053aca0053abc8143aaa0053aac9043a999043a9,0xc9204edc8a04ebc0a14eb96804e88e804e78aa04e7b1044e68f004e28e804e28aa04e28f004cdaa804bdaa804bc44124a5710449ab084499b3004989700498d0a0495c8a0493490548dc013483d804469701444c211544ab01044904c24480039448b30044789484468032430968042f,0xc90259094c058fd082587e0c0583c920532282552f083a52f082d52f082b52f88a852d883852d882952d8d2052b8c3052b892852b88a852b883852b892852888a8528882952888a8527a940525a9045258550525a904524a9205238530523c03251fc01351fe104518d03050dd1044f5,0x1301619007260890c05fc8b005fc44035fba0305fa60305f9e3005ee74005eac4035ddc8035d7c8035d663005d6e3005d3e0c05d2e00c5d2c00c5d080475cd80335cd80275cd70c05cd40a45cb00715be40c15b2c0c05b170c05b1c8115a8c0315a8c8415a5c0315a08f0059bd0c059a,0x94146699214669860a6639610660960865d924865d930465522826422282640c52063ec50263ec04363ec50463dc12463d405263d37006392d206392b206392d2063800566382f006372b2063758286242a5062464c062362506232cc062360526222e806222ac0622c03061c2403619,0xa3046bb904c6b7904a6b791406b490486b4a4146b3a2146b390416b192486ae90486ae8e106aec1426a8c1426a7c1446a6c1446a594c069b2e0069ad044698a414692a214692c502691970068b934068ba61068a95046869502686a30467d66106774e806773282677a282672a21466a,0x276f9d2806f819406f718486f767006f666106f64e106f61ac06f266806ec36806ec1e806ec1ac06ec1a826ec18c26ec9c806eb98c06ebd2806eac6106ea9a806e890486e8806c6e584266e465406e142c86e186146df55006dba3046ca91486c790486c791406c390486c3006a6c2,0x4e1075c321275cc0a473ec0a273e150273a054a73a80547379500734c21472f4032726130472613027248054722806c71c806a71c802e71c002f71c842a715802e71584327148036714822a713930070ea50470da30470da3047058862700806a7001848700806c6feb0c06fb98406fa,0x94847835a107834a10783cc80782848278266107811a827811882781e48077fe40077f81a277f80a277fc68077c9a8077980c4779804c77980c4778b2107779e007779a107778054777ca10776c84877680527769e00775c48276b96807689282768c4c075f961075c921275c901275c,0xc3407cac04a7caa0847a8c0a27a7c0837a7c00b7a7c0077a790a07a7c1037a5c0837a481237a255047a1021a7a1a4a079fa48279fa0a479f94c0797800f797c00579594c079190c479190c479094a078f92a078f548278a9a10786923078680a27844e107841e107841a187849c80783,0x6248827b4208204ac08204e4081f4ac081f986081a9c00811229280d228380da1448064212806a0a4803c124801c122800c032800c016800c0a27fe82237f5c2c07f1c0c27f1c0a27f18c807f0802c7f08c807ef8c807ebc1427eaa0487e3c0257d9c4847d7c0a47d7c0257d7c1227cf,0x804c8b8e6008b7ae008b7aa808b7a2c08b7a2488b7804a8b700338b78a828ab281289902a1899cc018984805896cc0188eca08888e280887e280881e2808784052873e600869d280869e600868c248868c02485d842685762c085760c28562608835c820831c680830660882e224a82e,0xc8a0908c820908a0a1908a0219088282908c830907a021907a0219068282904c2c0903a0a4900848490084848ff92828fd8a828fd88e08f188a08f1c4808dec4808d528218c508a38c402928c400b38c400338c428038c328038c2d0028c1c0268c190238c1d5008c0ae008b8aa808b8,0xe2019c8c5029c088219bb80549b780529a980529a880529a6b4089a2940a9a2904a9a2c302990c502979803195da482941c2849354821934482193302c2933004e933a282931940a91fc282919d208913828290d105890d029290d904890b828290b848490a22139092033909c980908,0xa82aa7d480aa69484aa69284aa5920caa59284aa4e030a991025a8ac520a82c042a81d400a6b8286a659680a649282a6490c2a648682a6482c2a648286a64d208a5a44c2a534252a538047a408027a40c04aa2ac048a278047a178027a179282a04b201a03e4089ffe0249dfe2809c8,0x421aaebc482aea4e80aea4c82aea4a82aea4882aeac680ae5c282ae5cc80ae1e480ae08ac0add8886add8884addc4c0adcc610ad62854ad5c00bad2c00bad17c00acbb048abacc80ab6c980ab6081eab6081eab50816ab54c82ab41c82ab48a82aac8a82aab4e80aaad408aa79504aa7,0x281ab74005db708854b68ec00b58e480b3ce084b3cdc00b3cc884b3ce480b3b8ca0b288aa0b288c84b278a84b27d084b25c884b1cc80cb1c404cb1b4d04b183610b182e10b18803cb0a8025b0a6610b096680b088025b076212b078b04b05a482b044904af70a12af7c4c0aefc482aef,0x259bbe420bbbd204bbbd0259bbd2049bbce181bbbe083bbbe180bb9620abb9221abb9005bbb9005abb64690bb34292bb16412bafe014baa8249ba3c284b9dc281b9dc281b99c2a0b98c281b9883a0b958382b95081db94e100b92c814b90e100b8de084b8bd00cb7948c4b74288ab74,0x6e0c0b06a2c0b0686c0b06e0c0a04e2c0a04a6c0a02e2c0a42a4bfc42a4bfb42a2bfb40e4bfb40e2bfb82a2bfa86a0bf580c6bf54d00bef8684bee82e0bee82a4bee82a2bee8286bee80e2beec848bc5c484bc4a484bc3a284bc3a084bc3005bbbf005abbf0059bbf80d1bbe8095bbe,0xc302c70c300c70c680c6dc380c6dc282c6dc280c6dc288c6c4cc0c6943c0c6941c2c6842c0c678033c5970a0c527030c51014ac45884ac44028ac3a848ac390292c340294c33002bc338c12c328492c326083c1e6007c1e0cc2c0e0aa2c0d0ac4c0c06c4c0c0ac2c0b0aa2c0b08e2c0b,0x4a0ac914a08c914a01c911a21c9100c9c9100c3c91c304c888d02c818922c818132c8100b2c7f8031c7d8d04c7c8d02c7b8132c7b8038c7bd300c79c700c79c301c79c300c794780c79c380c78c281c785380c7843a0c7801a3c780079c78003bc78c300c71d300c70cb00c70c308c70,0xac00d0ca500d0ba500d0a8145d0aa488d0980c8d0588a2d01c508cf76c00cf380a3ce3c070ce26300cdec141cdc6281cdb8c0ccd2aa00cd1a281cc7a083cc71290cc48321cc2c504cc0c124cc0ac00cb28845cabc500ca35510c964330c9600c5c968c03c955c00c9400c3c945a10c91,0x8a30d9a8a21d9a8701d9970c0d85c007d8340ccd75c122d7280a3d63a300d5fc824d56c822d4e80ccd435300d40005ad40c084d3cd0c0d3b8c30d389a00d36c824d32d280d2ec084d2ea282d2580b1d158039d1580b8d148039d14812ad108123d10ac00d0faa04d0fe800d0eac00d0d,0x8170df620acde7b184de280acde02348ddd1548ddd2348ddb230cddb1a41ddb1348ddb130cddb70c0dc802c1dc32072dc1c207dbd00a5dbc9045dbb00a5dba8341db98a28db58328db20321daf9301dad900cdac8341dab920cda98348da98258da99304da890c4da88e10d9a8e01d9a,0x3a1e6100e9e6101e1e6000abe608950e5f8942e5fe1a0e5ec01be5912a8e5801a5e548056e5310e8e520169e520ac8e400827e400807e400807e3f1229e3e02a9e3e03d0e370127e370a31e3602b1e369860e29c600e0d4701e0dc600e094690e098c28dfe00cadf78550df68530df6,0x4270eab4f00eaa0618ea61131e9a09b0e9a09a1e9908a9e9901a9e99401fe9501e1e958a03e94c025e900a0be7a21a0e760851e760849e7601d0e76031ce75030de75030ae750303e75029ae75b840e679a40e679840e6700e9e670aa1e6503a8e6501e1e6501a3e649848e620b03e61,0x6666ed30067ed3003fed3001fed3001bed3000fed30007ed30003ed3060eed1022eed186d0ed08650ed08648ecf8e01ec78207ec70e88ec50165ebf012debfc3c0eba],
   13,
   #[0xcc06603301540aa05502a815409904c82200ee07703b81540aa05502a81540aa044011008802201100880440220110088044000000,0x1870bb05942ca1650aa05502a8143088044022011007702ec15409904402200ee07703301980cc04402201100440110088044022000,0x30e14b89d44402200ff061c2ec17609904402200ff07703b81dc0bb04401dc0aa055022011006603301980880220110088044022000,0xc195a6ac25546a1b4fca6d536a98248e24711b08d84281fa8ce462e30e9610b085842a892dc85e3da1760bb05d82971430a184ea000,0x105b7e9bf4de74f0774836cda78d095f3af9d7acba341e1e48c9e5d82ec132096e4731fe0d0461c27510787b433016509084841dc000,0x15f0aded62aa8d546a67d22e84b3f29b54c564f919f89443911aa8913fc1a08c3857225b907877035218f89904401ed0e582a8044000,0x7623b11cbcd9267433a1904bfa54224c121c90e476232910c7dc3dd1bb8c004ac2010d606282f21790a304cc2640ee07702a8132000,0x40d1dc0c3861c30e17e8bf45d82ca1650b2859428612108c43fc1ed0f6872c3961980aa050c2861430a1850c2420cc05d82640cc000,0x42f1fe0ff07d63da1d38d8c6a42fd17e8b6c5b62db15c8ae45502a8132094c4a625312988c446223111004842200ff0770220044000,0x1ba0d485d82ec1650aa03fc1dc0ee06e83741760bb05d82ec1760bb04c822011007703b81980cc05502a81100880330110000000000,0x2ca1650a184ea27513209904a624212109084401ba0d486a43301980c3861c2ec1760b285941ba0dd055026411003301980cc044000,0x1a90c3861c30e1760b2850c28613209084402200ff07f83fc1fe0ff07f83741760bb04401980aa05502a81540880220110000000000,0x2421188880440220110088041e1ed0ee03741ba0dd06e83301980cc05d82ec11007703b81dc0ee06602a81540aa0440110000000000,0x1540a1850c28613209904c826411007f83301980cc06603301980cc06602ec11005502a811006602201100880440110088044022000,0x3da1e48f247923851c28d486a433018f8c3861c30e1760bb05722b915c8ae452e275132090841e1dc0dd06e82860770198088022000,0xb7d5beac5d5c8ab1558aac54daa6d52e29714529a14d0a5312327a33d19b5cc384ea22010bc85e40d1e48b284400ee0660330132000,0x52e28613a89b24a6239910085e42f21790bc85e41e20f107883c41e1fe0f687923c91e48e9c5b62ca12105502a80990330000000000,0x3741ba0cc061c30e1870bb05b62a813a89d448424212108c4462220110083c41e20f0ee061c2ec1760aa05502a80ee0330110022000,0x56129f93649904c826412dc96e4a624a92108e646221790787923961a90bb050c2530ff03b81dc0cc05d82a81540220088044022000,0x5511fe8bb45da2dc16e0b705962a91548a1c4ec27613289944a822111088844422100ff87fc3dc1ee0f707b82aa1210660198022000,0xc8d5cfac5d4b8a1850c25fd2ba92a484242110086f40d1ed0f4671b36b98b4b6c58328e8fac6c635211007f83741650aa0374066000,0xc40617b03581abc95dc2c391768884331f34f9a7cd3e69f34f567ab3c499e4cf267933419a0c8c61330996f8a6c5030c38088000000,0x8603c197a881a1cb08804401fe0dd06602ec1540aa055026413209904c822011008804402200ee06602201100880330088044000000,0xcf6650a86529a8b442fa06cec06b635b1ad8d4a6a53391940c7e54028f13f09924852070d906623200e583b813208803b81dc0ee000,0x81c3b91c30b6c5832b915c89b249523991888a245122891007d63eb1f58fac7d63c91ba0d045d8253118883c2ec16507f82640aa000,0x3211908c845fe2ff1770bb85ba29914c89dc4aa22210888443de1ef0ef07783bc1ab0d586ac31216709084401fe0dd06e8374154000,0x57329794bca1a4eb26492e08c6463231918c88241f1f60ee47723531878bb448624307f83b81dc0dd06e83301980cc0660330000000,0x72c3961b18d4868233899c4cc066031f18b4c3861c30e17a4bd25c727d929894c2750ff07b43da1650aa04401760660198088022000,0x5942ca1650ae451d24210bc5fa28612108c44401fe0ee07703521a90d486a42a813209903741980cc04402200aa0550220110044000,0x18babf75f32b155359f94816184e3b6f336456dab1831f903881c3ca1b20bf4550253110072c3741ba0cc06602ec1540198044000000,0xa6d503a70d32096e4b7253127693b49da3dd1ee8d546220f10128093c91d38e586b535a9a08a3a51d28e9474a182ca15c88c42ec000,0xbb15ae2ca55a8a2a50426012bc95e3281654ae650d2428ea072e3971ba8dd46a63421988c805da2ed1650ae430e1210660198022000,0xf797bcbda1ed0f687a33c91e26ef175f39e9cd2e256f93785b7ed9d6602e395eaa7e4f29dc0d0457224a90785fa18709903b8132000,0x29714b8a184a6242121090848423110787f83301980cc04401fe0ee06602ec132088044022011006602a80cc0660330198000000000,0x56129714b8a184b71f58f2472c35218f8c7c5b62db16d8a5c50c1ba0d485d82ec14309903fc1980cc05502640aa0220088000000000,0x51d28e92dc8e63961ba0dd06e83631b18d485fa264118883c2ca1650b285502a81540aa044013207702201100880220088000000000,0x1bc2de168233ab9c4c9e635a1569d44d0921090840d1ed0e9c6603301980b285942a813208c43da04401980cc0440220088044022000,0x19d5ce25e4ef2772da5c510672f3647debc4de04f027812f8d7c6be35e0adf56d8b4a57aabd54528092f49474a3a4b70ee0550022000,0x82bc15a0acde16f0b785bc2de16e83741a085a516d8a5c30e0ee06e8264132000],
   #[0x2a2aa36c47060c49061892a74239220e503cd84e3ccbfef1a3,0xabcc4332313b09359d39d56761fe504ac813fc416654f72a7ba7cdc23ea08775cc2839cc1ce60e731072849bcb48e2373,0x133b2980906098304c0cfa067d08aba635e391a1a870d408665c33231d351b71bd6bc55f220eb5ece8d8442c5e162f0b17c25d5442a0bef05f7848fd579e0e878cd9a66b4a3b647cd8e47a456423ea5e4b48dba7a95b3562943110ca884d3616a131,0x643d5bebadf656fbe3ba71dd08ee64735e39a91cd08abcc55e65cdb1c4e8866439aaa17550bb945d46e5230f91edc9a545c78683211b948c4447c523db91e949a545872e706738339a8dcd46e37411e978d60cafc264d331d2986b4285a12891f148f6e47c523db918798c37c61e630df79a39203488ae2d5515588dcac61f6b7d508a3922cc6d899314c94c2471f23579150c900a094b04a59d7c4ebe2110f088790fdc91fa400d22a191a14ebe275f1559f92014093a049b02328118c09fa049b0231812741296049b02328252c08c6a1eb4f47ac94544263afa8a45c433238c504a58866463ae219934c49d7c59e925c432d4f88664718a31d7240288664718a219918eb883ac431230f91551892a4460a1edd0ef68170409a205c12817813449e7e094b3af8979ec433211f52402aa014a3b62f4d17a3894fc4a72b7a167a6979b4bcce5e632f2e979b4bcce5e632f2e979b4bcce5e632f2e979b4bcce5e632f2eaf675e9ee47ff1ae091f344a7e253923ffba6cdd36647ff23ff91ffc8ffef0a1,0x1790cb0265ec92f5d97ac4a4125813321d9c07ce02a68ed3359c7e54c87a643d3476920142f76b7d304a5a46c514f2b7d367d7b06ad8436b7d30ede8761433be19a70bd085e7c2f22178f0edd8760c33ba19a50c779790cb02651db41909793cb03e643b2904adf5ca3b65f91151ad84363d232bfe883ad701a643d1e9188665856243ef29069476c228e128508ad8254c9166219908b382df4d6faa643d2f3c979dcc87a48b3345d8f48c6ebe375d1e9188664d1763d2334729a344d1ca68e534689a3447a46128934729a344762e3b1134729a344723e391934729a394d1a268d110cc9a394d1a26819107599dc4d1ca68d1340c99a0422b211571075b0ac4228ebe330f82adf5d6fb2b7df5beb878556fb2b7df32ca922cc4282210910a088424ec9e2141108488504421221411084b3d2441e237591077885044212214110849790cb02620f567a4990f4c87ab7df4196bf0356faebd9d15608ab0455b2471f156c91abc55b2471f156c91abc61f211475beba884c55829d4f15629c19d0642b7d3187c8735455e6bd9d5be9a093d049e3729187c8ab0455e611d508e98472c23927067351b979dd27de93ef3fbe9fdf523c691dd5bebadf6455e6094b053d827ec13f2009f004e85655ebba69511075948359ea2d0b5321e8866441d63ac11075aadb556da114708b48459c8856404d71dbb8ef506422ac10aef8f21c79023a8f1d448ab04a41ae3d3,0x8b19c599e2d22b69f8b48c599dc22260db2e9fa99849a323bb917fa8cb7465022df317259f414fa0a60db306da339cf492a67362f8a99e4c1b6f8377c00b8444db5e4d196340b1b1d6742b3e7268cbe8accb1e658f32c79963d6622658f32b29935cc92260f32eabbe0dcc2225d758c4bc625e312f18975339a9b654db6a679802dc370e2e7b17838c4b9135c89ae40f928af903e4800a4911022a8115408aa220f00000000002459990f4c87a643b2459990f4c87648b3321e9476c916651bb245992014a41a520b2402886647a463d231e90886647a463d2110cc8f48c5582219915508866441d62af31578883ac55828345419da0d15067676073afeb3d3407eacf4f9c2eb3d445582c2b11e918ab05b9322ac141a2a0ced068a833b3b039d7f59e9a03f567a78f48e70bacf5115608ab05b9327dcf67a4825ed9e96c2b110759cea4f336799b39d480fd47a46c39710cc8113c089f385d67aa88665b9326d793ccd9e66cdaf203f51e91b271c4332044f0227ce1759eaa21996e4c99e8c12f6d0b510758abcc09facf49027eb3d2e739b39cd685a8abcdb75e2af36e1d883adb902770540908866443328339419ca0bc506728339419ca0ce6706e82f115578aaa4554225d512e78971df6d2391f1c8c8e44c555e2aa91550895144a7e25391e978f4a47a4251db24028abcd2b2695934090b6ebdb876f5dd18598c09c558230b318138ab046222254910758ab648b8e458f4090a0b6d049e4ab52555922cc900af3471888a0b6c55922ac914f68a7b4559229ed107594834ebd6339d16b68832c39da2ac122c7b0e5c8362c9c74190922cc55822ac1156ca0ce5067277053b82a0ce5067248b3419ca0ce4f356520d3af7948359ea301953af5b3d460322cf5180c8adf6d71deb7db08afa478cea8a73b908e69d514e42a8bf5378a9b624239a6f1535f2a12f4d2a251db226691254890e40ef205b902a441d61147,0x149022ff512f391cbc6eae43511893bcefc9ade3693411aa9a3460c62717410e8e29c7d162717134db20354d1a48b124188fa2c7bca3e8b1ef28fa2c7bca3e8b1ef28a73c6ab633b717958b61c432e211768698c18d56ceaa755c989214c684a4adf249d886f4711e384909078e03d706e5fa91a8d8cddc5dd62d4708b9ae575f4565d3f2b879483c30ae18495837a0a2d70b67317134d9a12d633edbeb33b899cf560deb69f2458920c57c960f1f071782d0414a268a950c8859bc53c6e111306d974fc971395ea225e71e138f09df0c6a661306d974fdf06f1897630eb18158be318972cfb9666cc1b65d3f,0x840f41dc8d8f46b8e35cf23959340d407af49d7a718d8f5bb6eddfd586ea819df5321cb75116839e4543e2a19599eb123e049aa661510ca88b57072b8392f9897b6cd116129d5bec8bfd58fcace15189cae0e59c2ab80b5837976b493668ac1381e9cda4e07273676803835640e4eab6750c8aa9d4a3e65115480aa387511ba86e5,0xc3045fea469575818d8f4550e2ea71005976b46e1e4d0126b788425428a37071bde82d5414ca2df50647944f541e6840f21a889c6541e63fad1725a80a407e6cacd306d95c3c6c7ab06f1b608dafc5dde2eed5d1d8db046d7ece056eb78830c418220a10b219d79d3aee9cf5104d872f441ce20a31e748c4944caa271715b2883a4c5a660db,0x90a2260b1859b40e40ada22691bc88e1c46f76379d0780811f56fdab83511208802c165259716545843dc593e20590893a851437e22cb3,0x19226ceff37428a8646f7eb3c51a74b09657476251d15418a64ceb3e6f6f2f1495fe59f1a4b4d11e1a871c93d63cc51e67885dc776a38e1186e88535625a4a472500884554e3eab6d1084883bd431ec2dd5d1d886659226ba3b,0x20cb23958ee0c8e562719236396e0d70760f37086680d1c037e0c8908f88c48c381ec1eb506a87e9d950651332899964ccae1e5139,0x5c8651230fe5b110559bab339268096764644a59d93d348b64cba6a322513c68b7cc5b26329316f9b18ed66ae19c7257fa6c4548ba232908b69a60cabea87b11a19a80dca22a4329,0x126684d158bc2ae6b1f439ba14a9da1ad32ab882c8c170244d5586e85da45cd271b70a57943c4ac62c6db,0x899a6e851892b8c8d614a2055080eaca5d3d8e6f9d0421837a45be6100b0572ae8ed66421aeb0f2a86b151a3a33b90d9294d0420262713675f94df4a1d2ae0d1197881541ad65edb2d9f82b9445021fed073d967645b262d8d16e289c74352e278d0d4b84ac4203a2dcb59ab8b71465ba271d2cfb837a4568e3f9b,0x639d30d298e74c34a10d1082a94354a25acfab41b594354a25a6a9350d8a860c625216430a7986f3c384e7651143a86f3c384e3c7d0a798deec701a482310848d204684adb7d50c7a4d35b4de4e0326de9349c797a3c771df28f2f478ee3be51aaab68a5b4de34811a128c18c5feabaa95d1dac1bd6d3eb0dd5b86b052c0862a22d2f93a860c241e5e712c208474c2352521108b8a0a2c91a6c2031a3d8cb5c5c962ca708e9846a4bdaa48d11b498c18d7e1e3c271d179800c68f632d710bb885345c962ca710bb885346d2630631f1494844e00a69d508c98474c242611d3240a8da4c60c62a1f50b39f3cc9ade176f0b80859bc278e67190bb885dbccc5217710bb7a9a342dda16630b768598c4d46260d13518983561bab0810df18ad1437c61a9f0d4e8b81c539e30072bbe95df4aefa577d17038abe455f21be314328a19437c62b09157d8abe450ea286714328323d4d9e0c8b1b12a3ba519e25d3f1ddc8e7051dd28cf117cd8be645f3e2f9d,0x1468a1c7d4017b481c4f7a1a010ceb88ce4544a31110e808870460e22a2563748b0dc64a61cc3538fa9594d9566cab06b69c77ce332715f38ef9c664e2be71df38cc9c57d5f3eaead536781be4db4287b13d249ba75a752d3a97088b84450f6287b13d249e924bb5a87b143d89e924f492369337209b7ecd91a6c8b378e95df4aefa4d6f26b78c18c4caa6e9136ca9bca54d9e110f03e381f0c2ee6156f08558741cd92e1c77,0x10cc8846c42322fc310cc88464919ec8534017922c461f6482715128870442322a6b151288d044e52a313064489e1472da23295189872dc465223411542aeaa42e9eb69b150f8c18c4022482f132a85ac4745e133f1d3584e54272a60d52fec84e7c272a16b1024e846a546529f4f,0x47bd23bbb74551dd230631d178c18c589aa11d164aa9e3d411ea085037c81be40df2a0d7016581be4e7523e511b128f9ec4b120c8f2930a9b3c8f7add151e6791c1c4caa2655291e85ac44146205d1d1781cf40e762655132aa9b3c3e8a3a2f1831b3a0c4146577d0ff687d15bede9fbf3d24ab54d5aa6cc2756a9ab54c5a3e4c312618ab54d5aa616ed232f8b29c0f9e06f34fdfad73c43c221e1109c884e4270a20fd10848126d158a49b3,0x5ed92f6c84bb425c64a2b250b9279493a24a2b250b9279493a23a2f536788a9426a2130b09a884c2c454a3e671f1e8e88c741e3e671f1e8e88c741e1351098584bb425c6ba2d339caeaa4d152bf0b554c93fec9f1243d123da93a6555324e055fa387b7d6e1aaa9958e0976e494c2200b100585ac4aefa07370666c3d6c0e6e102e87fb43e8a26eb137489bac4dd2fa991051881743fda1f4510058802d4d9e1f7d0fbd87b543da6a08b,0xa1b3181496df42df216e517198a865027216f90b728eee444822a190e3b8da4d442230f918598eee45c6630f918599de8cef46306350d99283c9392d9476cb892bfc95fe29fb80f98a8644caad21f649bacffde5ba9d4f5367ac62c628eb0dd586e81e540e6e06f9458ba2c0d9f5ac93751dda75653afec93d0aad926ac62ae314f67d6a8eec2dc616e303ca88abdacf648150e3b8c4344caa29531e6aa46ed15067d1b24ac922c455522a63252db3ec603ea2339157a976b47c2a8323416ea3ba50f628ee943d8b46b50532764d586e899544c922343132a89bf446862701132aa3ba50f627a4981768abb4468649b314fd92584a2664d6f1f108f87c7c423e1f1b498da4c60c630631b498da4c60c63063586e922c49112485f69d4922c49112485f5367c0bb4a1865099283d9406c9fe24fd3150c8a8644dd626e9135289a8c4cc2265f14fd8a7ec52a62953196b84cfc45c61c710e7684e64447eb383178daf0cd02ea12b730cf985643866135109858e8bc622212ed097184bb425c6ba2d137489a8c26a2130b2f6bae9d601923a2f,0x5d48b0825752237691bbe88adc456e223f30a4929746f3a37931bb98dda442124a5d252e926fcec9acfad10849297494b64a5d252d88c4445fa22cb115b88c4445fa22cb115bbd13c4212223f10f48865c428287b1111f888fc447e223f10cb8865c432e21971084a1ec4093a049d67d688a65e88e2ca7119c813ec453227c113e08995411de315f15978865c4532a33151a2831ac44b6217b10a88744c42f621510c9aa86b432be1d110e888102432661933020b810257866bc331ce488b0cf19229530215aeaa4777216b112738939546262309116185ac4a18650996109b050c54d62af551dd9f564faae7d593eab9bf8cdfb269b334d499cb4ce56672d339580407cccb66a6cf586eb66ed1dd287b1403ca01e492b248b114fd8a54c94564a1724f29274490464a2b250b9279493a248234774a1ec4f4927a4914c38a37e4caad9d96d6a8590c2a8ed9d96d6a8590c2a8e29fb14a99f564faae7d593eaba9abd4d5eb1314774a01e500f28175403c9e9250f62805340288a7ec52a7043931698a29c192a0c93,0x58e09bd84de366e6737109bd84de366e6737109beacdd76682133fb82e0216ff0b8085bfc2132109327ce94594a2be10ab037981bb40c5a062727ce94594a2be0ccd037981bb40e86074127ce81cdc4c312615930c498564d6f128b894444a2e2511132aa9c8c0e8607413bcb9de454d9e074303a09d8acec4a77973bc885c042dfe762b3b1289c344c3a4d6f26b7a9b3c98764e27150c8a84c9a6e2a191509930ec54322a1327138a86454264d37150c8a84c98762a1915098a86454262a1915098a8645426a6cf5367a9b3d4d9e7e153eb6a9c8e7d3e27d713eb85dd44fae27d70b5881d040e8217010e19a88441b9a0dcd192e967dc1c5e482355499824511328897189e964dc038a03fb,0x163829cad7ca1877cc3b9243dd21ed90e5c872a43dd21ed90e5c872a6cc3166cac71f7cc48c495f07af88d7cc48c495f31231477c1ebe235f31227173661be0f5f11af989138bbe235f3123dd11e6a8f74479aa1c333655870cd63822717271c938e590a6b3657c1ebea8d90363147132a899544caa6ef32c9b8e914c2925a4b1966899544caa26550e3e871ec38fa1c7b19848cd54661efa6153678ccc465d6c71f19bcbe59460c626550e60871ec39821c7b36daa72b460c63063132a89954b3ee5a4b2d0296a56319e6b1b3539a641d63821075375d9bbccaefa3e511f238da4c61d630e3186b8c33c61d630e3186b8c33c66f69cad18818cb7460c616b106668323c624a30631656af0cc191e3121188f8c495e566306318318c18c745e369318368bc9460dae13d187e8c2dc191e0c8f16568a8641c1e306f038941c4a0e25071296afd6e1a58ed2c76961b4b0da0e4f0712838941c4a0e255367ac935649a0e250712cb7ac1c4a0e2596f58da4c1c4a0e25372399815649ab24d071283894aefa4d6f1831899553c5a4b3915098cd554d7aa6cf037981bcc0e8205bb,0x1b1b8d4eda752ce835367899ec4cf22985146e9fb546c6e353b1a198d0c49a024c053779b3a0c5426fa917d498363710278d4ec4fc234331a18b395c6c6e353b7349b5a7c5426d84d67419fb545426ce832718a3bec4caacd2b1386b389caa6e53c729e3899549adecd2b7cad8a84da75226f913788b37c1afac425088a86aac210eb24d0d5388fe5ee3699254e7386a74356b195f2bbe935bc38669cad4e7a96654b1db084b3779800b3ce0059e732a1967dcb52ac71f84259109567ea6ef32bbe8b0f4586e2c1316068ae54571e2b6b15b2a9b3c628e59e753678675c45320351097a976b4745e0e25070d8393c1c8ac85319668c9ec63a632dd070d8418420c20e1b,0x2e077b8d9543cae762655116889be561ba1d05638aadc3561ba229f0e9f8c394a48aa34b59268383c7d0a0e0f59b29957c614ad3a926bc97544b8aaa6cf1a75308632896b4ea49af6a6cf5367aa0ec6c6e353b1a198d0c59caef6e3742dba16d9d066651,0x22b24ec8a77b53b198983445de27c11f43b5a7da98a27172593b60bc667632f56b9a8e7e472121f2b0f95c6a3d5a1aa6cf5736864d57f72ad211ba0a693cb01e193320d48dd542eea20e90bbe87cac3e5691b148c38b29c568a8af145778adec56a2374915a889ade26550b58841b40df27c1f3e0e9ef64f7ae7a033cde841b40df26b373e0f9ef640dda7a033cde860d425f6213529b494da4a58252c124ad9256c916648b30b588432c218ab6e5,0x191ea9b3c38d2b33f0717838742ee617690830accfc2ed2a6cf219fafc157e0aae9518918c0a460320865042b89d044e66272d6c178bbe45c362ef9170d8bbe45c362ef9170d8bbe45c362741139989cb49c3a4347258992c0495fe07c7536ca9b6d4b22175f064481f1ca33a51570baf81b540d8206bf0baf818b40c32061728ce9455ca33a51570baf94674a2ae514728a281cb40f8eb0dd5b868da4c60c64bf525f092f7c9862990d13cb89d3c4caa105f064085ac6413305ef064783204191e0c8103ce83334191e0ccd06478ae8c3d0a29b713e68ba0c38be291b13f08325c9ade3ac5,0x45118745c6dfe36b91a988d4c46d26311118108c18c60c63021180f8334c612e2f9d36dabea6419123bb543eea5904dfb63bb51de58eed5f6be3bb91d178e4046d26356537edb4ea45df22ef9170d8b86c6d2630b31dda8e8bc6156302b15798b87c60422f25178e83224385a1d210e1682fb4385a0b4517f58c1a419a6a08b0b5885d741aba0d5d083683574c2925dad1d178da4d4d9e65b359a89bcf563fa59df5d9f87b6d80e6a8fd150c8b86d5c9e29e5,0x5e4a25170da7836341afe1c333758cb94c1b260d8d06c2835fc1c1e9dcf06b69bd84de360d7506b7835d41ade9e2d2cf8967c41ada6f61378d835d41ade0d7506b7a78b465ae0d6d196bcc0fe607f303f97a1cbd0e5e86b35144e4a2725139288cd4466a23345df20407015e80904047ebc3337799bbccdde66ed337799bbccdde66ed337d59be7cdf3a62d349429bbccdde68ee937799bbcd1a6631391895b214cfd9ea48746998c4e46256e69371f4af0cd6382280b140589f844fc21dfd0efe8774c3ba6bc33189c8c4e46256312b0ee98774c3ba6cac718a68c51db05ee693193f8c75c647a319518988c4bc6262312f193f8c75c64fe31d718a58c5249d1e4e472240910e563920d6d58d2b214c1ada1ddc82134108e1469196b835b5634a0d6d58d98cb5d490e3bb9015b80ac428d232d758d2ac6cc65aeae9506b6835b41ad60d6b58d2835a5f5320d6958d9ac694133a0853020380af42a8e32cb06ba835bc057a0a90d50c9a7bfcc5a614690a3496114b0d23bb90a34851a46256314f4618a30bc1ada8b354599b214c1ada0d6d5243835d41adeae957228af0cd63920d6d06b6ac6956366599f2c7b9619cb0c2bc3354339d88d4aca76633b289d93ce50ea56539639cad4e5669d4f2ca2934042c86589d26028551cdcce6d6b37339b5acf4aa7a3f3d1e9e834f3f679f92ca2934042c86589d26028551c645625e70b218c60c49d6154737339b5acdcce6d6b3d2a9e8fcf47a7a0d3cfd9e7e4645625e70b218c60c49d615476480b1c5566a276633b289d93ce58e72b539599bf64df9276633b289d93ce58e72b53959aa19cb3e232d73b279caccec9e72b3257f92bfc65ae322b3b279caccec9e72b311f288f941adac85358e28cb5c65ae8d5f06b69e8b4f42e7bb558e49e8b4f42e7bb534519fb3caefa0d6d18a5af0cd394257eb2bd295bc4ad562ca718808e3346fa635311a1b8c4446ef32bbeb84f479ae3cc554c6876cc624e14410aa38f33c047a312518888aea4522a293b1de58091c1db20ed922088c1bd48be3dd1377995df47c0230631eed8f37c385a308b2c068c22c38e236bb18928c22c624a308b0a21870b419120ef1,0x14c934bf981fc42ee698054e53a6064365e028b1f4ad324d2fe698054bbaa5dd5300a00014bf9ce3ed39c69ca74fe9835cd394e27638f15afd954116bf1d5549a729d551aa07f5045aaa4d551aa0c94e75afc2c2f76659b5045a72b49ba217755e78a9b3d4192288f3eac9f3dd0f0264d35045afc2c3c46a3c13e7b85dd455222a4b1508967c455222a9115258a92c54222a1115488aa4454962a4b15088a845b06a2a9115258a845b55a023f4774b1c54c5a662d337589b6d45be66eb136da88f943a020d6d06ba835b62d2e344b0b218551c5be616430aa38b7cc2c86154711f28590c2a8e23e50e80835bc28d316970a34cb94e2d2a6ef337769bbacdde66eed3775a3ba631b228a7144aac724384e1c272c319fb3ce2ce1c272c319614c6f82342518a7873541c321bf70e138371c369e1c2706bf88f9c47cec8536429ac715638a59f106b6ac7141ad2b1c5,0x4acb1d1788a94987649bf24928e8bc93faf57b7b1188b8c4e2e27177b11bd89446f2237711be8e8bc2a8e22e30aa388ca4082222e32480923ec920248fb3e268e8bc937249b324dfaf0ccf6de7a7f254992a44270a133f254992a44270a133f3c4c9e24cef5277a33cac9e44cf6de7a7f11bc88ddc270a133f11bc88ddc270a133f3c4c9e24cef5277a33cac9e44c2a8e1385099f851a4270a133f0aa3851a5003a801b0aa384e14267e14691d1798524f2b279131d179e564f2267d053e6d84e14267ebc335d5498ffcc412baa932029882d7f62670730a48e8bc758a3ac51d628e8bd7552bc333169af0ccc5a6bc333169af0cc7772bc331ddcaf0cc7772baa958d9a8d7563dea35d58f8967dcb5025a815d54acd44340a59a8acd4699274c931055a60642fda28990008800247d4e9ceb0004a73ad4d9e9b5f00008000539d6a6cf4e53a5fcd2fe697f3340f80005394e6c57000085dcd39429ca74c3aa64ad2f12001d4d0185dcc4e16001d0001a61c5300a9805,0xa7b74f16927f49d3e4e5730cc82e0c1706a4734f7a879f4684634230f0687816096622a52521927f4453229bd62f2aa624288204430a2088a9493668017400b8a824fd8a7ec514dbbc7de06aa3bb91d178eee45106280127ce89f049596a7876c1292a5c09e204f1261d934dc2c8615470b2192a5c2a8e4a970278813c4f17e4dc31441afec44f8232d7196baa3f4937e665127ce92b2d00367ed53f67b60940fa207d14f2c8590c2a8e16430aa38aadc556a78bf3328985249db68ee943d8926fc98be29b75d54b7e1db086d84370888a10c507a282f1414c0d5428d214550a34851547d1e3e8d81aa9fb54fd9ebc336c21b610c521e290f6c44b6224521e290f3c5f98524fd9e7ed53f679fb54511e28851447b5cac510ad82f6c12b606c7d0e3e8570888a43c521e290f14879994479aa3ccf16a68b51cfd8a7ebb14878a43c47f21385099f88fe4270a133f13e09fb1428aa337d09c28b534270a342316f98d08c5be605639043a91cd002e80174d27a005d002e8017400ba3ba50f62bc3314ac8a2c44f12277b13a089cce820ee1112593a095504aa8255412a9fca4fe527ee33f719fca4fe527ee33f7185104fd8a8ee943d892c9d7866d81b6c0d8eee477723bb91ddc8a20d51fa22a51ddc88ca4745e265511948f33479964dc31d1789f0551fa3af31d17927f4453e229f,0x117248b929f7b20e0878bc288203870455865f41da20e0f13ba89dd44eea27752cf8967c465ae32d74f778383ce2ce6a855011879d440461e1b11fc9bf2cdf9219d755468510c50ee0a7b051caa0ed4fde52b1,0x1eb30302817f556761a1f30a48e8bccc2a65cd5d54aeaa4531ad6936b808e8bd7552baa95d548d08c531a28e5143b81f9c0faaa7991a178d0a44e4617790d008a19c67ea4f8b27c49505c616e28671437ab5c5668ec49f6559bc7ed29ea3e6343138d86c6a3e3a2f1b0d8d47dcd7ebaa91f818fadd5a5a2cf12722938fca81672851d3fbd5fc3bfa72b527479bd0405061ce70f57b304c2ef29d9b0f3b8774c2efaa2210f3b85e74cca21ead,0x487099fa67cc087e133f4d5d89a944d4abaa90d4f89a9446f226a511bc9f2e4f9727cb93e5c9e554f2aa79553caa88b8c101608814d478023416c209af51f9a8bad471e17015e1984f5427aa49bf24dc99934cc9abaa9461b9f084d67a025d01259e2fc967e62d31d178e8bc53fa229914fe84e14594f04653cef9acf4efc23a233c5f8903447f222991d1788c6c460e3a2f1d17a8904368a0627145789cfdb15ad21f,0x13c5ab3514d9aa5385299a91454898a37851b9a4edb2266a5385299a91454898a37851b9a27c10ed9a5fb52fd697ed4bf5afec64a8a9b111ddca357c7d02bc33735f8cb8c7d02bfb11b938dd5c6eae37571f408dd5c01ee37571bab803ddcd7ef1f712f3893ac481a3ac51d618e9fc74fa25e75e198eb1475863a7f1d3e893ac758a3ac31d3f8e9f4481a37291b938db8c6dc225e75e198dca46e4e36e31b70893ac6e5237271b718db84481a23f91dda8eecc775e3bad0b218551c28d23ac51d618e9fc74fa16435e198eb1475863a7f1d3e8551c758a3ac31d3f8e9f428d237291b938db8c6dc216435e198dca46e4e36e31b708551c6e5237271b718db8428d214551dda8eecc775e3bad0b218551c28d23ac51d618e9fc74fa16435e198eb1475863a7f1d3e8551c758a3ac31d3f8e9f428d237291b938db8c6dc216435e198dca46e4e36e31b708551c6e5237271b718db8428d214551dda8eecc775e3bad735f967f4b3ee59fd2cfb967f4b3ee59fd2cfb8b2a459522caf16548b2bc595227c513e189f044f8a27c313e0b745c4f8a27c313e0b72e44f8a27c313e092a4c9526dd176e8bb745d48c22ca916548b2bc59522caf165489f144f8627c113e289f0c4f82dd1713e289f0c4f82dcb913e289f0c4f82ae6d16548b2a459522ca916548b2bc595227c513e189f044f8a27c313e089f144f8627c113e289f0c4f82336713e289f0c4f82332119b38cd9c4f8a27c313e08cc844f8a27c313e08cc8466ce336713e289f0c4f82332113e289f0c4f8233216e8b8cd9c6642dcb905a182d0c13a6531729379487449e6241512f781fac49e607d9120a81f4c0fd607eb03ec81f6415f207d303e980c9405ba02b302b28994c4c0625074f608cd9c66ce25ef4f26897bc66ce24f34f26893cd3c9aa8e1120aa7bc53de603a1101780cf43eee07eb019280c940fd602f50f6781f6405ba02dd03ec81f4c056602b36c17803dc0fa602b3040a81fad3d8207f34f2681fac0fb29ec103f0a79340fb207d34f60a79340fa6d3b9071a8194c0b560483021d800cc00429e4d03f781f7406e203710833adc34309e18410c0385fe42fce17e54f16a6ed4592e157b569188fe4bb5a0e6559f085e3c2efa177734d988fe42afa179f4c39a66f42afa3a2f1b49851a428aa14690a2a82c1415f60b05057d8e8bc2c8615470a348515428d2145502b7815940ade05650a2f8512d78666c830980aeaa447f2261d,0xe6bf70889d7b55d4eb3a52d1d967f46d2633671b498cd9c3c061dfd17fa8bbe4364e1b290d938da4c6d2636931b498bfd45fea2ff517fa8cd9c66ce336719b38bbe45df22ef9177ca6c5e827abc335230a918548e7413da09ea917d48bea45f13f6a918548c2a46152308aa8c554627ed276d8aa8d7866bc335e19af0cd48bea45f13f693b6c4fda4edb13f6af0cd78664edb5e19af0cd48bea45f5230a918548c2a4614d8cd04f6827b413d5e19a917d48bf413d13e0d04f44f83413d523989f057866bc334d7ad04f55076a40d4d8898524c2925dad2ed6976b5cd7ee6bf69d4b9afc9a02d3a969d48e8bc745e3a2f1b498da4c6d26e6bf735fb4ea5a752e6bf12f3b4ea5a7523a2f1d178e8bc6d2636931b498cd9c6642336719908cd9c66423367199082bcdcd7ed3a969d4b9afc4bcee6bf1275b9afd5086e6bf5421b9afd50864edd276da6cd4423e1e8b140589f849dba4edb69d4b178c809a3f0336158fc0ca9be8a0d3f628fadcfd8a3eb71f5b9fb14809a98631f5b9fb147d6e7ec51f5b8fadcfd8a3f034cd695b04ad826def36f795714ab8a6cf33679953c4a9e26c3b361d95b04ad826def36f795714ab8a6cf33679953c4a9e26c3b361da5fc5e3ee97f10002820940002000320248fbfd66a2a83d4f26a53d522b2550d2a8695434cc4665db3641906ddf052662332ed93e74471af8295e198551c28d216430b218551c28d215470a349836c745e5d3f1b498551c28d2620d0d8586c2435c21adf0abe855ec2aea5e710d8586c2435c21adf0abe855ec2aea662332edbcae578666c8536419836cbfbe5d3f2e2196b44b59e620d24b798834918e6c85364197ba4bdce5ee32f70979c48db65e7123199b214d9065b4d2da596d1cb68a6c8536419994cd90a6c830bd1851540aee05750968840f64a8a157b004a8024c004e0025075198b4c676e33b51ddcb162d8b6a9b1136429b20cd90a6c831ddc815f40af6057702ba815f40af6057702baa5eb5cd7e93c15a17851a428aa92c5735fa4095685ee6bf4794ad0bd685ebc615e33af1a57866bc615e33a924d78d2a499523996a04b4766c851ddca5fb52fbec5e5735fc5f2e318e3e291b498f89c7d023e571f408f95c28ea3db31eb68da4c796e3c711b49851d465ba97fb,0x13c5a9e2d4f168385c1c229e2d0707aa0ed5076a83b070baa0ec1c229e2d0707a78b41c2e0e114f168385c1c220e170708a78b41c1ea83b070b8384550760e17541d838453c5a0e0f6039b01cd860f190558f7cb89e5c4f2e279713cb89dcd7ee6bf594bacd5d66aeb3576387bdfec745e3a2f1d17b9afc745e3a2f1d1794f058e1e60191d178e8bc745e5f1d2f8e979dcbcee36931b498da4dcd7e36931b498da4ca25ac70f2e3e8da4c6d2636932dc096e04b5b65adb19b38cd9c66ce336719b38cd9c9e4ac70f2cb68cd9c66ce33672c6296314b0ae58571d178e8bc745ee6bf1d178e8bc745e49b3638798064745e3a2f1d1797c74be3a5e772f3b8da4c6d263693735f8da4c6d263693238fb1c3cb8fa36931b498da4cb7025b812d6d96b6c66ce336719b38cd9c66ce3367228bb1c3cb2da336719b38cd9cb18a58c52c2b9615d91f6c80b6387b23ed9016c70f647db202d8e1ee6bf795c906e4836e41b120dc906dc8362e6bf735f906e4836e41b120dc906dc836241b920db906c4837241b720d8b9afdcd7e41b920db906c4837241b720d8906e4836e41b120dc906dc836241b920db906c4837241b720d8b9afe320ae6bf735f9070c838241b920db876d43b66717338b69c5cce2da717338b69c5cce2da1db10ed7b2accaa6a55210eda954d4aa421db30eddb2aed3622000300008000c0002f1557088a78b4745e3a2f1b498cd9c66423693],
   9,
   11,
   #[0x8610c2183e0740e01982f05e0b01482805009c120240480880f81902e0580900f01c0300400800800c00800,0x13c2684b8931242444688910e2084007f0fa1e83c8780ea1c83886e0d81a8308610b81682a8510a013826047,0x1c8384700de1b635c6b8d41a4344678ce196310608bf17a2ec5c8b616a2d4568aa1542a8540a41482885009f,0x2584ac9492523e4688d11722c4548890f21a434851052064007f8fc1f63e07a0f21e03bc768eb1d63a0738e4,0x32a648c398630a614c117f2f85e8bb1762c057cad9592a4534a6149290518a29442824f89d13826c4c09792d,0x3cc794f29df3bc76ced1d53886f4dc1b83706d8db1b43666c8d91b035e6b8d71ae34c688d099d338664cc198,0x4768e91ba3746a895122224448810fa1c4348610a21042083d07a0c412819009fd3f87e8fb9f23e07b0f61e8,0x514a2944286506a0d3fa7c4f09d1392704de9ad342654ca99131a624c096d2c2564a895128a4c49092123243,0x5aab51692d25a0b3d66acd59aafd5eabc574ae55c2b4564ac957aad558a9d53aa3542a814ea9852aa494728d,0x624c418730a610c1d81b02604c05802fb5f6bed7caf75e8bc9782f05debb974ae75ceb856fadf5b8b6d6dad6,0x698d2da534868cd15a1b4267eced9db3a674ce19bb37668ccd9833065ccb195326648c8d8e31a632c618bb13,0x736e61cbb9672ce41c7b8a714e25c33826fcdf1be3796eedd5ba3716c6d79ae35b6b2d55a9b526a4d45a734e,0x7c8f89f0bdd7baf71ed3d87b0f61eb3d57aaf55ea3d1798f29e1bbd772ed9db3b3762eb5d3ba674ae89cf39d,0x84d0961242284307e0f41c8370660ac1081b03605c06809005ff3fd7f4fe9fbbf67e8fcdf7bee7dafadf2be5,0x8eb1ca37c6a8cf19e3045a8b51662a4538a31422844c89710e2143f8790da1b4358690ca194318590a213c26,0x9a333265cc999131a61cc097f2f65d4b99692d259cb295b2a6524a393f2724c49191b22642c829031fa3cc77,0x4d3],
   #[0x140de8ee72543302a198050cbc2865dd432ad94a03764d2b90a26fb956ac41ff245f6f4172a17567e8f9be46f912db7d34893091dd39347366734e1eda70f593e5f3bc9e5de4e7b90e21acf525ed5abb605b1b32,0x53ce9430259e4922f248b8b22cfd4a4d397d238b051c621b74e67b320bd9904ecc81cf6962cc17046854f041090afec1c2da0e10899668bec6aa1e3154b47dd8c4c6c6d6ec611d3408dc8e62e1692c5752e281be,0x4cd3da669d9334ea99a74e0d81b983eee28660031fdd971bb4abcaa2933b49070d36b869af021f8fcb2edd8c582826f7e92ef21068aa2944afc22277d108bbcd442ec8a7dbd457309eb57457a40ee8904713ea09,0x61c3a27eadce8139788e4f402bc7a08a9b199f1bf9031ec018f5d7e5cfb3b7d2316aa4e16b9b04890455e797a26426bac76da838e5da2d06201e1f9355bbf83595ff66ae16f428389b8a30c2e025730120eabaad,0xbc92bbb6a576a68439b1dda8d7f2a300404362021adbc6e55ced44b2f62596257c50ba524f85682b72d43e5689f2b42c121eebc0f44d69a26b1bfb04ee7c0125d015a521ed290bf2ba8a553752a9b3ac8321b134,0xac912f7f0576a3a307c9eef2087b41ec920348a33af6d8985e6e6288177c4d2605d0e24af93e50bfe18cff0b87f85b38826a1dc790ee3c330c18502b628115ecdaf25ec63e0431f02170c052d9e205528702c9de,0x6ae600943bafb862d2bfde988d64310b2184b93343a051197ab27e6538141131e9f3b0eb3b0a4fd212fd5040cee86b36b94948b1262d34a4d333a291cafbc757d88556b3d5f398af8f373226428b02143f1d0b9a,0x8618d1527c29c3214e188a04a009870aae25b57003c62208565948e237d28b054d934a6b81e2230c589fcce32954e2dcb2e677c8f285a5976becca3ed1012e36867a531d9298eaef8f7c360b000b6a864148eaa8,0xbc82040d03a0681a8e29914d31cde20ba86230894dbe890b9f3107f54bc1c7c43133948907b344409aee7416fab2e34bc32432acd195664a84472579992bca6f9b12e4bf092328e9c066dcf75ba6ec220f0a085b,0xf9cdb32834085875a1366b10d855217bf50ce6b85dfa2569865f21b964192eb5b8b52dc5a6861a8b703e8b141be0a85083fe38a5f0e9069b931fb72c6edca3f09d945a6dece366a545ca94d1de411ef208579041,0xf72356c130779902a6c73f057f3a9334973dbffbc0251566c087f6043c450ecf8443ec0136ff80627bc1af8d92b6448231cff2a9e06db9e7aba0f531278437b4e53f962e9006122097edd85ac5c1e63e052d222a,0x428c1984ddcc26ecbd955fae418da2443b9941dcc9d82024f4a3b2a745953157c15ce549cb2a4e395270ca937e429172147f951d9ca8ec65475f21381908f8ca8796543b72a0b190856ca81ce540e32106fb1028,0x25d722f694a0d3ad6243ecf654ba4224430d70d87c7f6493fb233fe15c549f5184d338c2abb18c6723f1391f79c8fb4e47d819b1e3917ad9a6b4b42f4769003b46d0bb2ce7791bef447871bfb84a6c2a5cc851b5,0x22cc89164cf0c1470f2dbfcc9d4a834bf31941c073c1a1ddfc81c507107d91cf802caad073258bbbda401e5427ed0327e8954193f1f4978fa4b07d05c3e82b1f40e8fa061a096d163b96211f3108f63034906b2a,0x3c4a0a34b149180048bfcdd59fe8a966ba642332ffc890239c6adce0753b3d3a193d26a7f286351431a7a18cd50c666863314318da1824d0c11a8608b43044a1821d0c0ee8602f4301410a410851c0428dc213eb,0x73d8dfdc2326b0d2783d00e210cf007ea766b53b2ca9d694f6fa89867c4c23026114130751a194c90b5981148a727853926c16025c85e7642d4b216a0dc9e45ba3489ea229f6157549515e0b9e2b60f15aedb186,0x3593573a9474e153f48958d96efa66116c87ac49c76a6673aeea8f52b07a815db1b81f2ac3ea32fa8987d8e4001ec1efb4757da397f99e6025ac9913df2413c79c2e3c7576297ee0bc6704e7382735c11e9a0440,0x401d8a00bdb4f525422621d921e945baf84227f8e3944356b0bc80944e3fbe61fdf28fef907f7c63fbe21fdf08fef807f7be3fbde1fdee8fef707f7b63fbda1fdecab2c06fb3f58b471fd60f79a182e4845d504a,0xdf21ac20656103270816497c4cc3ea037b3cbb4806521c4bd8d512e8965286c019ca00ce4c066c756349951a2216c9e5928d2d03d6ae364d8d30cb29d08102cba61a92394ad3ee731a93f46f41b3094b8c880462,0x9905a18c9271c3c0f508696e42566e3215600f814291227092d1be71625886164a0e8789845146c6a9dc9cd43f1f2c4d1345248a879c524a0fc97a213318e056d7bab672d6c0a33a317a7895f572d0365161507f,0x716b7808dc8c2a7a54a01312a09894d9b09ffb048cf923e744a17a23f0ec969ccb8df2289d6892eb44868dbada43a2b83e2d24989fdbd106dc7678ee588c7b484064e0db165e6651740b46184ad80252a01294f,0x4f0064a68bb3c28e39160cb972822356ff8a65c1525ba2d8ad0ba1a2022a8b3f5d18fae3ea7a7913d31625ca59d4cc0ea65ee700d835ddbfc841fe41eff20b73045d512a02d5c37515179c2ab33178350639795f,0x3d868f1d1cb8e85fcf9a1e614d1930d28f5286a93c3549d9aa4e61f72a67461de652fdc2f742707d52052e8f4d9ea343216d629f24f0cda785853c2549e1294f0642780b53c0589e0204f0092780453c0209e00f,0x1d995a4688476369580ea48c296eaca5115d462b319d4134dc4f5a51883b0759c9ff190e08d58a2c49ae64d0ead097ba872e83b9130565182b20c13ce4b0d6da4041a526ef883028abd9e95dfb429ae90641db55,0x11824bebb2fd0cd7e86598c05b9a0059916e8c28691473424a74413a6209d0104e79cf3214f89eae1965d1b7f883c5f28040abb73d594436188ad90cdab1981d51c9d0fe4e4f0eea207f0cf6252758d33b4fb69,0x4f4fea9333db66e8139b109c77985199903e96616f76ca575906a74769e1a5d9a2088bb0a13278a9930f9a65a81e242b275d812efc3deaf5a1404e6d9dc9fb2705396c1c7d8629e8877ed565c81318bc9618b3f6,0xc4c8a35e3af3c752c58d727c4bc5afd1fc3fc5ab254311a816712390128ac7ff353065f2a8f71641d4aec1862d200bf326393399f2d616dbd053a4518ef1c8d11cf20e998bd88cd4b7e8095e28233bca77af936e,0xf3e160d8492b272dee95ef8dea388995d33de45c6b1e1fd5008d34c3b6503a72c91279e42c55060b7a46bb50606077c30394b31c5a1cbf86049c3024c181250c09186048bd718cdc87a0c01ff06cf7132b486945,0xd7578ee0923ce583b84bd46e3dbf8d731f5898f9a024d1307a3c33f93e02c507f9b2232c8e4b56ca084cfa87093115bdb2f34910da488613034f7065a95b5fbf9a2a62ad09675874b6bbb1532521fb8595999ca1,0xe940ea45f6361b632ccb69e22b4f1106268fc24d05f1787163fa2a932b49105a487150802942907cc30f15d2280d03251147c45823205119027df761d4b9843585db68ec4c846143c20d9ce07acd1f0856f839f,0xf5d093be76b5606a8e84e38586db42f2aa3d88b9203ed84766be3da7ff8506d151c57e6d5c173c70ac60414dd576305950c6f0005fb5c08a6c3aea979754bbbaa5d5d52e6ea97138c08890446791b7f456340a82,0x8d8b3c7e00107299733f7a914868a79ac75416611e9e06ea5ae18eb694759dd7c99c6f8ce6085bdd70d8b003273c934f770eb99446703ec9b099be71fb722ddb9166003a7ba1847da0118dbdc88639dc852e4b80,0xd35901d263d6084f56beecec7fdd306d24172d93c9340ab99c366df0df43c89665c91f4d8581124c405f255927c6b894b046e52f90ec39480aa464549201c6040dfbe24f9166b08b22fe0a4e50b01eb74b91b168,0x4c1e261048ae80a6f068e921b732e77aa737cca7de653e4365d84f69b8aab20c615062e8287786b943c6719bae4b0d72585811724bd0ca5e85af0158e78833715d24681b8795ea9c7a5365b8861c0b70ecd2baf,0x105e25a4e4223667142c75c40f4100121c19a0fc8a76233c9ac8a1846524138b661c8c51a0114a012b36961f43b0d9d4b4fff5a64675252aee8c685670793183c985a432e0f0550781383c070391bd305d3662a7,0xf88547a283b489a34a8f4392aeba7883300558432f407ed18aae9b28665b7cec9047e40cd3a5451e86e8b80579efced86f2df2eda40fcd7670eee796aeb6539514ae6f3d7379ab9b515cda7ae6d3a4841c8d975,0x3c80b148ad6f64397b04b0199d97ca62c44b7270bf73a4a6cd1f9946e488a96af14550645e8322d0b3a68f9bc6ba93a51108533d2299a99b87a1b206964ba5fd4f9f06576d315ae22aa71119b88704d54adccadc,0xca00e524f44bc13a83c54371dc79c250826bbbe424f2d2676684fb3193be053669d6e5eda2aa7eb09b0c81d2140e8f2c81571bc57731b53e0ab9ae49fa045f291d9ed8609892a834119c89c21e46f0f22b348937,0x5f1289e277fa2348d113be8859965264b281b9061056b1d2235b378bd6c217d0e024d017789935ac552d0692234d42a7a08f]⟩

private def level18 : Level :=
  ⟨15,
   324,
   #[0x666666666999999999666666666999999999666666666999999999666666666999999999666666666640e260079801d9038640e260070199809990266406660199809999a60666469991999986666196604016ee1804016d1e404790060271809c61991866506664199ae180066628624a18901998a66029e0000a70c28440169005a0790020270809c2199c84040666c1188e18106662c420b10831900366001e40522821058121c2b600101394027a003c419910664066681919a181a442186064b88039900e6401e40121c0a0a144162360050138c0278003c41991066406664191aa181c442286062b88039900e6411e40601320033998089870261c0600f1803c81992066406660199a6181586216604878821990666011e404aa020033198189870a41c0600f9003c8199a04640666811986189586216604079809990666011e40400cee6004009d1870461c0600f1803d0199406640666019986189b86226604079809990a66029e4058b02842658b029830a60c0600f1803d0199a04640666a109a8119586246646079811990466401e606d0824ac092b01b0309003e400f6003e01996046406666109981199062446460f98039900e6403e60620c244c089c011b0026300643099031980330264c0664889921198462612460298809910166006646800e500c920c184c0863012430290305803006640266188986119246249246429890991816620664604a204878121c301b13e004f800c06db0180c19a30466c180039980a444c6493111831872c01c860702622701894863023722104f800c06d901a4419990468c188039930a620c6483190231913e01c844],
   13,
   #[0x9ab4d5a1c0a5652b28393f8936477171077425212009002f4000],
   #[0x6da11b30c6da11b6846cc31b30c6e9d1ba746e9d4b89c62d3167f459f7167f459f70eee432e30cb743bb91e924130104bec6b431acf4130104bec22a508a7c22a508a7c22a508a7dea896b63578950eee444cd2c71cb1c12c71cb1c12c694b1c9573ac3bb90eee43bb90eee44347051a40d6d035b40d75035bc3eb7323a4c8a31bbcc3bb913a3c4e470eee44481110e56fb5035b56f91035b56f9f0defc34230defc3423035d414690c53431470c5343147035d4314d0c51c314d0c51c314f1bbcc0d6d1bbc41db50c4ac1db3618fc0997026441469021340847051a40dc5037140d7d035f40d75035bc040100fec146900adc02b1051a40d6f0fadc32d75b2040d8b5be440d8b035f56f9f035f40d6d035b40d6b035ad6f91035a40d695be7c46d711b54462f118b4098b185245dad1baec6dbf718de1bbb15df44d6f1665458ed163b459e7135bc4d6f163b430630c18c2655099546ebb1b6fc58551611c6cc356a64b35720edc30630c18c801b0c18c306315df4764f0995426551cacc2655099544d6f1b2ac40f70feb41c331b2ac30630c18c31470995426550c51c6cc31b30c327b0c9ec327b0c74c31d30c74c1c3301cdc073701cdc32cd01cdc0e4f038940e25163b458ed161b4586d05c0416ff01cdc073701cdc1c7131e9c0e4f038940e25038940e25592ed70395c0e40e2503894a83b05ac4074301d0477971de4564bb592ec762b1d89477971de44177505c0416ff1d8ac762505ac4270d098763b0f0f48c3d231476c51bb083ac2ac10f48c29152884ca32b011bc28250a09404fd0e314051100f1c48fd0c75c21990e31421990c75c38c51d7bc75ed0c75c29170e314110f010ac0287],
   2,
   4,
   #[0xfb730],
   #[0x224b2161d0533c145d8af03dae11dede25258b3a84b81687d0ab1]⟩

private def table : Nat → Level
  | 0 => level0
  | 1 => level1
  | 2 => level2
  | 3 => level3
  | 4 => level4
  | 5 => level5
  | 6 => level6
  | 7 => level7
  | 8 => level8
  | 9 => level9
  | 10 => level10
  | 11 => level11
  | 12 => level12
  | 13 => level13
  | 14 => level14
  | 15 => level15
  | 16 => level16
  | 17 => level17
  | 18 => level18
  | _ => default

def count (k : Nat) : Nat := (table k).rowCount

/-- Each word holds at most 32 consecutive fixed-width entries. -/
private def field (words : Array Nat) (width i : Nat) : Nat :=
  readBits ((words[i / 32]?).getD 0) ((i % 32) * width) width

/-- Exchange pairs of positions in a 16-by-16 bit matrix. -/
private def swapBits (v distance selector : Nat) : Nat :=
  let diff := (v ^^^ (v >>> distance)) &&& selector
  v ^^^ diff ^^^ (diff <<< distance)

private def transpose16 (v : Nat) : Nat :=
  let v := swapBits v 15 0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa
  let v := swapBits v 30 0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc
  let v := swapBits v 60 0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0
  let v := swapBits v 120 0xff00ff00ff00ff00ff00ff00ff00ff00
  v

private def fromTriangle (k data : Nat) : Rows :=
  let lower := (List.range k).foldl (fun board i =>
    board ||| ((readBits data (i*(i-1)/2) i) <<< (16*i))) 0
  let symmetric := lower ||| transpose16 lower
  Array.ofFn fun i : Fin k => readBits symmetric (16*i.val) k

/-- Periodic direct snapshots limit reconstruction to two small expansions. -/
def getRow : Nat → Nat → Rows
  | 0, _ => #[]
  | k+1, idx =>
    let lev := table (k+1)
    if idx ≥ lev.rowCount then #[] else
    let data := field lev.graphs lev.graphWidth idx
    if (k+1) % 3 == 0 then
      if k+1 == 18 then Array.ofFn fun i : Fin 18 => readBits data (18*i.val) 18
      else fromTriangle (k+1) data
    else
      let parentWidth := width (count k)
      extend (getRow k (readBits data 0 parentWidth)) (data >>> parentWidth)

/-- Return the action bits for one row with their exact length, including zero padding. -/
def rowCode (k idx : Nat) : Nat × Nat :=
  let lev := table k
  if idx ≥ lev.rowCount then (0, 0) else
  let group := idx / 32
  let inner := idx % 32
  let positions := (lev.offsets[group]?).getD 0
  let start := readBits positions (inner * lev.offsetWidth) lev.offsetWidth
  let stop := readBits positions ((inner+1) * lev.offsetWidth) lev.offsetWidth
  let len := stop - start
  (readBits ((lev.actions[group]?).getD 0) start len, len)

private def mask64 : Nat := 0xffffffffffffffff

private def mix64 (x y : Nat) : Nat :=
  ((x ^^^ y) * 1099511628211) &&& mask64

private def scramble (h : Nat) : Nat :=
  let z := ((h ^^^ (h >>> 33)) * 11400714819323198485) &&& mask64
  z ^^^ (z >>> 29)

/-- The index refines each vertex's neighbor-degree histogram with its neighbors' histograms. -/
private def graphHash (g : Rows) : Nat :=
  let degrees := g.map card
  let neighbors := g.map (vertices g.size)
  let base := Array.ofFn fun v : Fin g.size =>
    let hist := ((neighbors[v.val]?).getD []).foldl (fun acc u =>
      acc + (1 <<< (4*(row degrees u % 16)))) 0
    mix64 (hist &&& mask64) (row degrees v)
  let salts := base.map scramble
  let keys := (List.range g.size).map fun v =>
    let total := ((neighbors[v]?).getD []).foldl (fun acc u => acc + row salts u) 0
    mix64 (row base v) (total &&& mask64)
  scramble ((keys.mergeSort (fun a b => decide (a ≤ b))).foldl mix64 0)

/-- Every returned row still requires a checked isomorphism to the expanded graph. -/
def isoTargets (k : Nat) (g : Rows) : List Nat :=
  let lev := table k
  if lev.rowCount == 0 || g.size != k then [] else
  if lev.rowCount == 1 then [0] else
  let h := graphHash g
  let bucket := readBits h 0 lev.bucketsLog
  let tag := readBits h lev.bucketsLog 10
  let first := field lev.bounds (width (lev.rowCount+1)) bucket
  let stop := field lev.bounds (width (lev.rowCount+1)) (bucket+1)
  (List.range (stop-first)).filterMap fun delta =>
    let entry := field lev.entries (lev.indexWidth+10) (first+delta)
    if entry >>> lev.indexWidth == tag then some (readBits entry 0 lev.indexWidth) else none

end OrderTen.Data

namespace OrderTen.Verify

open SimpleGraph OrderTen.Decode OrderTen.Canonical

def listed (k : Nat) : Array (SimpleGraph (Fin k)) :=
  (List.ofFn fun i : Fin (Data.count k) => graph k (Data.getRow k i)).toArray

theorem getRow_mem {k t} (ht : t < Data.count k) :
    graph k (Data.getRow k t) ∈ (listed k).toList := by
  simpa [listed] using
    (List.mem_ofFn.mpr ⟨⟨t,ht⟩,rfl⟩ :
      graph k (Data.getRow k t) ∈ List.ofFn (fun i : Fin (Data.count k) => graph k (Data.getRow k i)))

def transferMap (k : Nat) (g : Rows) : Option (Nat × Rows) := Id.run do
  for t in Data.isoTargets k g do
    if t < Data.count k then
      if let some f := recoverIso g (Data.getRow k t) then return some (t,f)
  return none

def checkTransfer (k : Nat) (p : Rows) (s : Nat) : Bool :=
  match transferMap (k+1) (extend p s) with
  | none => false
  | some (t,f) =>
    decide (t < Data.count (k+1)) && checkPermutation k p s (Data.getRow (k+1) t) f

def Verdict (k : Nat) (p : Rows) (s : Fin (2^k)) : Prop :=
  let H := expand (graph k p) (neighborhood k s)
  Found H ∨ ∃ Q ∈ (listed (k+1)).toList, Nonempty (H ≃g Q)

theorem checked_transfer {k p} {s : Fin (2^k)} (pass : checkTransfer k p s.val = true) :
    Verdict k p s := by
  unfold checkTransfer at pass
  cases found : transferMap (k+1) (extend p s.val) with
  | none => simp [found] at pass
  | some pair =>
    obtain ⟨t,f⟩ := pair
    simp only [found] at pass
    obtain ⟨hi,ok⟩ := Bool.and_eq_true_iff.mp pass
    exact Or.inr ⟨_,getRow_mem (of_decide_eq_true hi),checked_permutation ok⟩

def checkMove (k : Nat) (p : Rows) (s : Nat) : Move → Bool
  | .embed f => checkEmbedding k p s f
  | .transfer => checkTransfer k p s
  | .failure => false

theorem checked_move {k p} {s : Fin (2^k)} {m : Move}
    (ok : checkMove k p s.val m = true) : Verdict k p s := by
  cases m with
  | embed f => exact Or.inl (checked_embedding ok)
  | transfer => exact checked_transfer ok
  | failure => contradiction

/-- Each successful step checks its proposed witness. Its resulting cursor
only predicts the next action. Require exact exhaustion at the row boundary. -/
def replay (k : Nat) (p : Rows) (stream finish : Nat) : List Nat → Cursor → Bool
  | [],c => c.bit == finish
  | s::rest,c =>
    let result := move p s stream c
    checkMove k p s result.1 && replay k p stream finish rest result.2

theorem replay_sound {k p stream finish} (xs : List Nat) (c : Cursor)
    (pass : replay k p stream finish xs c = true) {s : Fin (2^k)} (hs : s.val ∈ xs) :
    Verdict k p s := by
  induction xs generalizing c with
  | nil => simp at hs
  | cons a xs ih =>
    rw [List.mem_cons] at hs
    have checks : checkMove k p a (move p a stream c).1 = true ∧
        replay k p stream finish xs (move p a stream c).2 = true := by
      simpa only [replay,Bool.and_eq_true] using pass
    rcases hs with eq | tail
    · subst a; exact checked_move checks.1
    · exact ih _ checks.2 tail

def rowCheck (k t : Nat) : Bool :=
  let p := Data.getRow k t
  let code := Data.rowCode k t
  replay k p code.1 code.2 (Packed.canonicalCandidates (graph k p)) ⟨0,[]⟩

theorem maskStep_of_checks
    (allRows : ∀ k < 19, ∀ t < Data.count k, rowCheck k t = true) : MaskStep listed := by
  intro k hk idx s
  have bound : idx.val < Data.count k := by simpa [listed] using idx.isLt
  have rel : (listed k)[idx.val] = graph k (Data.getRow k idx.val) := by simp [listed]
  simp only [rel]
  intro _ sat dominates saturated least
  have incl := (Packed.mem_canonical_iff _ hk sat s).mpr ⟨⟨dominates,saturated⟩,least⟩
  exact replay_sound _ _ (allRows k hk idx.val bound) incl

end OrderTen.Verify

namespace OrderTen.Verify

/-- A closed block covers consecutive parent row indices. The cutoff
lets the last block extend beyond the end of a layer. -/
def block (k : Nat) : Nat → Nat → Bool
  | start,0 => if start < Data.count k then rowCheck k start else true
  | start,height+1 =>
    block k start height && block k (start+2^height) height

theorem glue {k start height}
    (lo : block k start height = true)
    (hi : block k (start+2^height) height = true) : block k start (height+1) = true :=
  Bool.and_eq_true_iff.mpr ⟨lo,hi⟩

theorem past {k start} (bound : Data.count k ≤ start) (height) :
    block k start height = true := by
  induction height generalizing start with
  | zero => simp [block,Nat.not_lt.mpr bound]
  | succ h ih => exact glue (ih bound) (ih (by omega))

theorem block_sound {k start height} (pass : block k start height = true)
    (t : Nat) (inLayer : t < Data.count k) (lo : start ≤ t) (hi : t < start+2^height) :
    rowCheck k t = true := by
  induction height generalizing start with
  | zero =>
    have eq : t = start := by simp only [pow_zero] at hi; omega
    subst t
    simpa [block,inLayer] using pass
  | succ h ih =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp pass
    by_cases before : t < start+2^h
    · exact ih left lo before
    · apply ih right (by omega)
      rw [pow_succ] at hi
      omega

end OrderTen.Verify

namespace OrderTen.Verify


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t0_0 : block 0 0 0 = true := by decide +kernel


private theorem order0 : block 0 0 0 = true :=
  t0_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t1_0 : block 1 0 0 = true := by decide +kernel


private theorem order1 : block 1 0 0 = true :=
  t1_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t2_0 : block 2 0 0 = true := by decide +kernel


private theorem order2 : block 2 0 0 = true :=
  t2_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t3_0 : block 3 0 0 = true := by decide +kernel


private theorem order3 : block 3 0 0 = true :=
  t3_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t4_0 : block 4 0 1 = true := by decide +kernel


private theorem order4 : block 4 0 1 = true :=
  t4_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t5_0 : block 5 0 2 = true := by decide +kernel


private theorem order5 : block 5 0 2 = true :=
  t5_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t6_0 : block 6 0 2 = true := by decide +kernel


private theorem order6 : block 6 0 2 = true :=
  t6_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t7_0 : block 7 0 3 = true := by decide +kernel


private theorem order7 : block 7 0 3 = true :=
  t7_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t8_0 : block 8 0 4 = true := by decide +kernel


private theorem order8 : block 8 0 4 = true :=
  t8_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t9_0 : block 9 0 4 = true := by decide +kernel


private theorem order9 : block 9 0 4 = true :=
  t9_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t10_0 : block 10 0 5 = true := by decide +kernel


private theorem order10 : block 10 0 5 = true :=
  t10_0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t11_0 : block 11 0 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t11_32 : block 11 32 5 = true := by decide +kernel


private theorem order11 : block 11 0 6 = true :=
  (glue t11_0 t11_32)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t12_0 : block 12 0 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t12_32 : block 12 32 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t12_64 : block 12 64 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t12_96 : block 12 96 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t12_128 : block 12 128 5 = true := by decide +kernel


private theorem order12 : block 12 0 8 = true :=
  (glue (glue (glue t12_0 t12_32) (glue t12_64 t12_96)) (glue (glue t12_128 (past (by decide +kernel) _)) (past (by decide +kernel) _)))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t13_0 : block 13 0 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t13_32 : block 13 32 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t13_64 : block 13 64 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t13_96 : block 13 96 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t13_128 : block 13 128 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t13_160 : block 13 160 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t13_192 : block 13 192 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t13_224 : block 13 224 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t13_256 : block 13 256 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t13_288 : block 13 288 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t13_320 : block 13 320 5 = true := by decide +kernel


private theorem order13 : block 13 0 9 = true :=
  (glue (glue (glue (glue t13_0 t13_32) (glue t13_64 t13_96)) (glue (glue t13_128 t13_160) (glue t13_192 t13_224))) (glue (glue (glue t13_256 t13_288) (glue t13_320 (past (by decide +kernel) _))) (past (by decide +kernel) _)))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_0 : block 14 0 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_32 : block 14 32 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_64 : block 14 64 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_96 : block 14 96 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_128 : block 14 128 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_160 : block 14 160 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_192 : block 14 192 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_224 : block 14 224 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_256 : block 14 256 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_288 : block 14 288 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_320 : block 14 320 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_352 : block 14 352 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_384 : block 14 384 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_416 : block 14 416 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_448 : block 14 448 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_480 : block 14 480 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_512 : block 14 512 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_544 : block 14 544 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_576 : block 14 576 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_608 : block 14 608 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_640 : block 14 640 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_672 : block 14 672 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_704 : block 14 704 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_736 : block 14 736 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_768 : block 14 768 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_800 : block 14 800 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t14_832 : block 14 832 5 = true := by decide +kernel


private theorem order14 : block 14 0 10 = true :=
  (glue (glue (glue (glue (glue t14_0 t14_32) (glue t14_64 t14_96)) (glue (glue t14_128 t14_160) (glue t14_192 t14_224))) (glue (glue (glue t14_256 t14_288) (glue t14_320 t14_352)) (glue (glue t14_384 t14_416) (glue t14_448 t14_480)))) (glue (glue (glue (glue t14_512 t14_544) (glue t14_576 t14_608)) (glue (glue t14_640 t14_672) (glue t14_704 t14_736))) (glue (glue (glue t14_768 t14_800) (glue t14_832 (past (by decide +kernel) _))) (past (by decide +kernel) _))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_0 : block 15 0 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_32 : block 15 32 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_64 : block 15 64 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_96 : block 15 96 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_128 : block 15 128 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_160 : block 15 160 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_192 : block 15 192 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_224 : block 15 224 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_256 : block 15 256 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_288 : block 15 288 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_320 : block 15 320 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_352 : block 15 352 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_384 : block 15 384 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_416 : block 15 416 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_448 : block 15 448 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_480 : block 15 480 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_512 : block 15 512 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_544 : block 15 544 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_576 : block 15 576 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_608 : block 15 608 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_640 : block 15 640 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_672 : block 15 672 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_704 : block 15 704 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_736 : block 15 736 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_768 : block 15 768 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_800 : block 15 800 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_832 : block 15 832 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_864 : block 15 864 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_896 : block 15 896 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_928 : block 15 928 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_960 : block 15 960 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_992 : block 15 992 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1024 : block 15 1024 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1056 : block 15 1056 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1088 : block 15 1088 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1120 : block 15 1120 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1152 : block 15 1152 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1184 : block 15 1184 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1216 : block 15 1216 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1248 : block 15 1248 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1280 : block 15 1280 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1312 : block 15 1312 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1344 : block 15 1344 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1376 : block 15 1376 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1408 : block 15 1408 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1440 : block 15 1440 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1472 : block 15 1472 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1504 : block 15 1504 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1536 : block 15 1536 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1568 : block 15 1568 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1600 : block 15 1600 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1632 : block 15 1632 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1664 : block 15 1664 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1696 : block 15 1696 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1728 : block 15 1728 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1760 : block 15 1760 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1792 : block 15 1792 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1824 : block 15 1824 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1856 : block 15 1856 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1888 : block 15 1888 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1920 : block 15 1920 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1952 : block 15 1952 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_1984 : block 15 1984 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_2016 : block 15 2016 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_2048 : block 15 2048 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_2080 : block 15 2080 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_2112 : block 15 2112 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_2144 : block 15 2144 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_2176 : block 15 2176 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t15_2208 : block 15 2208 5 = true := by decide +kernel


private theorem order15 : block 15 0 12 = true :=
  (glue (glue (glue (glue (glue (glue (glue t15_0 t15_32) (glue t15_64 t15_96)) (glue (glue t15_128 t15_160) (glue t15_192 t15_224))) (glue (glue (glue t15_256 t15_288) (glue t15_320 t15_352)) (glue (glue t15_384 t15_416) (glue t15_448 t15_480)))) (glue (glue (glue (glue t15_512 t15_544) (glue t15_576 t15_608)) (glue (glue t15_640 t15_672) (glue t15_704 t15_736))) (glue (glue (glue t15_768 t15_800) (glue t15_832 t15_864)) (glue (glue t15_896 t15_928) (glue t15_960 t15_992))))) (glue (glue (glue (glue (glue t15_1024 t15_1056) (glue t15_1088 t15_1120)) (glue (glue t15_1152 t15_1184) (glue t15_1216 t15_1248))) (glue (glue (glue t15_1280 t15_1312) (glue t15_1344 t15_1376)) (glue (glue t15_1408 t15_1440) (glue t15_1472 t15_1504)))) (glue (glue (glue (glue t15_1536 t15_1568) (glue t15_1600 t15_1632)) (glue (glue t15_1664 t15_1696) (glue t15_1728 t15_1760))) (glue (glue (glue t15_1792 t15_1824) (glue t15_1856 t15_1888)) (glue (glue t15_1920 t15_1952) (glue t15_1984 t15_2016)))))) (glue (glue (glue (glue (glue (glue t15_2048 t15_2080) (glue t15_2112 t15_2144)) (glue (glue t15_2176 t15_2208) (past (by decide +kernel) _))) (past (by decide +kernel) _)) (past (by decide +kernel) _)) (past (by decide +kernel) _)))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_0 : block 16 0 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_32 : block 16 32 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_64 : block 16 64 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_96 : block 16 96 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_128 : block 16 128 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_160 : block 16 160 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_192 : block 16 192 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_224 : block 16 224 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_256 : block 16 256 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_288 : block 16 288 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_320 : block 16 320 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_352 : block 16 352 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_384 : block 16 384 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_416 : block 16 416 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_448 : block 16 448 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_480 : block 16 480 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_512 : block 16 512 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_544 : block 16 544 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_576 : block 16 576 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_608 : block 16 608 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_640 : block 16 640 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_672 : block 16 672 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_704 : block 16 704 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_736 : block 16 736 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_768 : block 16 768 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_800 : block 16 800 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_832 : block 16 832 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_864 : block 16 864 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_896 : block 16 896 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_928 : block 16 928 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_960 : block 16 960 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_992 : block 16 992 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1024 : block 16 1024 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1056 : block 16 1056 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1088 : block 16 1088 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1120 : block 16 1120 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1152 : block 16 1152 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1184 : block 16 1184 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1216 : block 16 1216 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1248 : block 16 1248 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1280 : block 16 1280 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1312 : block 16 1312 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1344 : block 16 1344 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1376 : block 16 1376 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1408 : block 16 1408 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1440 : block 16 1440 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1472 : block 16 1472 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1504 : block 16 1504 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1536 : block 16 1536 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1568 : block 16 1568 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1600 : block 16 1600 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1632 : block 16 1632 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1664 : block 16 1664 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1696 : block 16 1696 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1728 : block 16 1728 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1760 : block 16 1760 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1792 : block 16 1792 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1824 : block 16 1824 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1856 : block 16 1856 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1888 : block 16 1888 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1920 : block 16 1920 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1952 : block 16 1952 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_1984 : block 16 1984 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2016 : block 16 2016 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2048 : block 16 2048 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2080 : block 16 2080 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2112 : block 16 2112 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2144 : block 16 2144 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2176 : block 16 2176 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2208 : block 16 2208 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2240 : block 16 2240 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2272 : block 16 2272 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2304 : block 16 2304 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2336 : block 16 2336 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2368 : block 16 2368 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2400 : block 16 2400 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2432 : block 16 2432 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2464 : block 16 2464 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2496 : block 16 2496 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2528 : block 16 2528 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2560 : block 16 2560 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2592 : block 16 2592 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2624 : block 16 2624 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2656 : block 16 2656 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2688 : block 16 2688 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2720 : block 16 2720 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2752 : block 16 2752 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2784 : block 16 2784 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2816 : block 16 2816 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2848 : block 16 2848 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2880 : block 16 2880 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2912 : block 16 2912 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2944 : block 16 2944 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_2976 : block 16 2976 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3008 : block 16 3008 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3040 : block 16 3040 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3072 : block 16 3072 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3104 : block 16 3104 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3136 : block 16 3136 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3168 : block 16 3168 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3200 : block 16 3200 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3232 : block 16 3232 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3264 : block 16 3264 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3296 : block 16 3296 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3328 : block 16 3328 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3360 : block 16 3360 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3392 : block 16 3392 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3424 : block 16 3424 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3456 : block 16 3456 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3488 : block 16 3488 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3520 : block 16 3520 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3552 : block 16 3552 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3584 : block 16 3584 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3616 : block 16 3616 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3648 : block 16 3648 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3680 : block 16 3680 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3712 : block 16 3712 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3744 : block 16 3744 5 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t16_3776 : block 16 3776 5 = true := by decide +kernel


private theorem order16 : block 16 0 12 = true :=
  (glue (glue (glue (glue (glue (glue (glue t16_0 t16_32) (glue t16_64 t16_96)) (glue (glue t16_128 t16_160) (glue t16_192 t16_224))) (glue (glue (glue t16_256 t16_288) (glue t16_320 t16_352)) (glue (glue t16_384 t16_416) (glue t16_448 t16_480)))) (glue (glue (glue (glue t16_512 t16_544) (glue t16_576 t16_608)) (glue (glue t16_640 t16_672) (glue t16_704 t16_736))) (glue (glue (glue t16_768 t16_800) (glue t16_832 t16_864)) (glue (glue t16_896 t16_928) (glue t16_960 t16_992))))) (glue (glue (glue (glue (glue t16_1024 t16_1056) (glue t16_1088 t16_1120)) (glue (glue t16_1152 t16_1184) (glue t16_1216 t16_1248))) (glue (glue (glue t16_1280 t16_1312) (glue t16_1344 t16_1376)) (glue (glue t16_1408 t16_1440) (glue t16_1472 t16_1504)))) (glue (glue (glue (glue t16_1536 t16_1568) (glue t16_1600 t16_1632)) (glue (glue t16_1664 t16_1696) (glue t16_1728 t16_1760))) (glue (glue (glue t16_1792 t16_1824) (glue t16_1856 t16_1888)) (glue (glue t16_1920 t16_1952) (glue t16_1984 t16_2016)))))) (glue (glue (glue (glue (glue (glue t16_2048 t16_2080) (glue t16_2112 t16_2144)) (glue (glue t16_2176 t16_2208) (glue t16_2240 t16_2272))) (glue (glue (glue t16_2304 t16_2336) (glue t16_2368 t16_2400)) (glue (glue t16_2432 t16_2464) (glue t16_2496 t16_2528)))) (glue (glue (glue (glue t16_2560 t16_2592) (glue t16_2624 t16_2656)) (glue (glue t16_2688 t16_2720) (glue t16_2752 t16_2784))) (glue (glue (glue t16_2816 t16_2848) (glue t16_2880 t16_2912)) (glue (glue t16_2944 t16_2976) (glue t16_3008 t16_3040))))) (glue (glue (glue (glue (glue t16_3072 t16_3104) (glue t16_3136 t16_3168)) (glue (glue t16_3200 t16_3232) (glue t16_3264 t16_3296))) (glue (glue (glue t16_3328 t16_3360) (glue t16_3392 t16_3424)) (glue (glue t16_3456 t16_3488) (glue t16_3520 t16_3552)))) (glue (glue (glue (glue t16_3584 t16_3616) (glue t16_3648 t16_3680)) (glue (glue t16_3712 t16_3744) (glue t16_3776 (past (by decide +kernel) _)))) (past (by decide +kernel) _)))))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_0 : block 17 0 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_16 : block 17 16 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_32 : block 17 32 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_48 : block 17 48 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_64 : block 17 64 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_80 : block 17 80 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_96 : block 17 96 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_112 : block 17 112 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_128 : block 17 128 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_144 : block 17 144 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_160 : block 17 160 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_176 : block 17 176 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_192 : block 17 192 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_208 : block 17 208 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_224 : block 17 224 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_240 : block 17 240 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_256 : block 17 256 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_272 : block 17 272 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_288 : block 17 288 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_304 : block 17 304 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_320 : block 17 320 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_336 : block 17 336 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_352 : block 17 352 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_368 : block 17 368 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_384 : block 17 384 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_400 : block 17 400 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_416 : block 17 416 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_432 : block 17 432 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_448 : block 17 448 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_464 : block 17 464 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_480 : block 17 480 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_496 : block 17 496 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_512 : block 17 512 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_528 : block 17 528 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_544 : block 17 544 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_560 : block 17 560 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_576 : block 17 576 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_592 : block 17 592 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_608 : block 17 608 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_624 : block 17 624 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_640 : block 17 640 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_656 : block 17 656 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_672 : block 17 672 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_688 : block 17 688 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_704 : block 17 704 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_720 : block 17 720 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_736 : block 17 736 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_752 : block 17 752 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_768 : block 17 768 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_784 : block 17 784 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_800 : block 17 800 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_816 : block 17 816 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_832 : block 17 832 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_848 : block 17 848 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_864 : block 17 864 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_880 : block 17 880 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_896 : block 17 896 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_912 : block 17 912 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_928 : block 17 928 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_944 : block 17 944 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_960 : block 17 960 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_976 : block 17 976 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_992 : block 17 992 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_1008 : block 17 1008 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_1024 : block 17 1024 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_1040 : block 17 1040 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_1056 : block 17 1056 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_1072 : block 17 1072 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_1088 : block 17 1088 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_1104 : block 17 1104 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_1120 : block 17 1120 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_1136 : block 17 1136 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_1152 : block 17 1152 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_1168 : block 17 1168 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_1184 : block 17 1184 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_1200 : block 17 1200 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_1216 : block 17 1216 4 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t17_1232 : block 17 1232 4 = true := by decide +kernel


private theorem order17 : block 17 0 11 = true :=
  (glue (glue (glue (glue (glue (glue (glue t17_0 t17_16) (glue t17_32 t17_48)) (glue (glue t17_64 t17_80) (glue t17_96 t17_112))) (glue (glue (glue t17_128 t17_144) (glue t17_160 t17_176)) (glue (glue t17_192 t17_208) (glue t17_224 t17_240)))) (glue (glue (glue (glue t17_256 t17_272) (glue t17_288 t17_304)) (glue (glue t17_320 t17_336) (glue t17_352 t17_368))) (glue (glue (glue t17_384 t17_400) (glue t17_416 t17_432)) (glue (glue t17_448 t17_464) (glue t17_480 t17_496))))) (glue (glue (glue (glue (glue t17_512 t17_528) (glue t17_544 t17_560)) (glue (glue t17_576 t17_592) (glue t17_608 t17_624))) (glue (glue (glue t17_640 t17_656) (glue t17_672 t17_688)) (glue (glue t17_704 t17_720) (glue t17_736 t17_752)))) (glue (glue (glue (glue t17_768 t17_784) (glue t17_800 t17_816)) (glue (glue t17_832 t17_848) (glue t17_864 t17_880))) (glue (glue (glue t17_896 t17_912) (glue t17_928 t17_944)) (glue (glue t17_960 t17_976) (glue t17_992 t17_1008)))))) (glue (glue (glue (glue (glue (glue t17_1024 t17_1040) (glue t17_1056 t17_1072)) (glue (glue t17_1088 t17_1104) (glue t17_1120 t17_1136))) (glue (glue (glue t17_1152 t17_1168) (glue t17_1184 t17_1200)) (glue (glue t17_1216 t17_1232) (past (by decide +kernel) _)))) (past (by decide +kernel) _)) (past (by decide +kernel) _)))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t18_0 : block 18 0 0 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t18_1 : block 18 1 0 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t18_2 : block 18 2 0 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t18_3 : block 18 3 0 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t18_4 : block 18 4 0 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t18_5 : block 18 5 0 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t18_6 : block 18 6 0 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t18_7 : block 18 7 0 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t18_8 : block 18 8 0 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t18_9 : block 18 9 0 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t18_10 : block 18 10 0 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t18_11 : block 18 11 0 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t18_12 : block 18 12 0 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t18_13 : block 18 13 0 = true := by decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
private theorem t18_14 : block 18 14 0 = true := by decide +kernel


private theorem order18 : block 18 0 4 = true :=
  (glue (glue (glue (glue t18_0 t18_1) (glue t18_2 t18_3)) (glue (glue t18_4 t18_5) (glue t18_6 t18_7))) (glue (glue (glue t18_8 t18_9) (glue t18_10 t18_11)) (glue (glue t18_12 t18_13) (glue t18_14 (past (by decide +kernel) _)))))


theorem allRows : ∀ k < 19, ∀ t < Data.count k, rowCheck k t = true := by
  intro k hk t ht
  interval_cases k
  · exact block_sound order0 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 0 ≤ 0+2^0))
  · exact block_sound order1 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 1 ≤ 0+2^0))
  · exact block_sound order2 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 2 ≤ 0+2^0))
  · exact block_sound order3 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 3 ≤ 0+2^0))
  · exact block_sound order4 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 4 ≤ 0+2^1))
  · exact block_sound order5 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 5 ≤ 0+2^2))
  · exact block_sound order6 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 6 ≤ 0+2^2))
  · exact block_sound order7 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 7 ≤ 0+2^3))
  · exact block_sound order8 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 8 ≤ 0+2^4))
  · exact block_sound order9 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 9 ≤ 0+2^4))
  · exact block_sound order10 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 10 ≤ 0+2^5))
  · exact block_sound order11 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 11 ≤ 0+2^6))
  · exact block_sound order12 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 12 ≤ 0+2^8))
  · exact block_sound order13 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 13 ≤ 0+2^9))
  · exact block_sound order14 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 14 ≤ 0+2^10))
  · exact block_sound order15 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 15 ≤ 0+2^12))
  · exact block_sound order16 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 16 ≤ 0+2^12))
  · exact block_sound order17 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 17 ≤ 0+2^11))
  · exact block_sound order18 t ht (Nat.zero_le _) (lt_of_lt_of_le ht (by decide +kernel : Data.count 18 ≤ 0+2^4))

end OrderTen.Verify

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1.H2 :=
  OrderTen.Canonical.registered_of_mask_rows OrderTen.Verify.listed
    (by decide +kernel) (by decide +kernel)
    (OrderTen.Verify.maskStep_of_checks OrderTen.Verify.allRows)
