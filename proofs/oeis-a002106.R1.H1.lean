import OMAReductions.R_oeis_a002106_R1
import Mathlib

-- Step oeis-a002106.R1.H1: hypothesis H1 of reduction oeis-a002106.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a002106

namespace OMA.AuxStep
open OMA.S_oeis_a002106
abbrev Code := List ℕ
def code {n : ℕ} (p : Equiv.Perm (Fin n)) : Code := List.ofFn fun i => (p i).val

theorem code_inj {n : ℕ} : Function.Injective (@code n) := by
  intro p q h
  have e := List.ofFn_injective h
  ext i
  exact congrFun e i

def comp (a b : Code) : Code := b.map fun i => a.getD i 0

theorem code_mul {n : ℕ} (p q : Equiv.Perm (Fin n)) : code (p*q) = comp (code p) (code q) := by
  unfold code comp
  rw [List.map_ofFn]
  congr 1
  funext i
  rw [Function.comp_apply, List.getD_eq_getElem _ _ (by simp)]
  simp [Equiv.Perm.mul_apply]

def valid (n : ℕ) (c : Code) : Prop :=
  c.length = n ∧ c.Nodup ∧ ∀ x ∈ c, x < n

instance (n : ℕ) (c : Code) : Decidable (valid n c) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem exists_code {n : ℕ} {c : Code} (h : valid n c) : ∃ p : Equiv.Perm (Fin n), code p = c := by
  obtain ⟨hlen, hn, hb⟩ := h
  let f : Fin n → Fin n := fun i => ⟨c.get ⟨i.val, by omega⟩, hb _ (List.getElem_mem _)⟩
  have hf : Function.Injective f := by
    intro i j he
    have he' := congrArg Fin.val he
    have e : (⟨i.val, by omega⟩ : Fin c.length) = ⟨j.val, by omega⟩ :=
      List.nodup_iff_injective_getElem.mp hn he'
    exact Fin.ext (congrArg (fun x : Fin c.length => x.val) e)
  let p : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  refine ⟨p, List.ext_getElem (by simp [code, hlen]) ?_⟩
  intro i hi hj
  simp [code, p, f]

theorem full_codes {n : ℕ} (U : List Code) (hv : ∀ c ∈ U, valid n c)
    (hn : U.Nodup) (hl : U.length = n.factorial) :
    ∀ p : Equiv.Perm (Fin n), code p ∈ U := by
  classical
  let A := (Finset.univ : Finset (Equiv.Perm (Fin n))).image code
  have hs : U.toFinset ⊆ A := by
    intro c hc
    obtain ⟨p, hp⟩ := exists_code (hv c (List.mem_toFinset.mp hc))
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp⟩
  have ha : A.card = n.factorial := by
    rw [Finset.card_image_of_injective _ code_inj, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have he : U.toFinset = A := Finset.eq_of_subset_of_card_le hs (by rw [ha, List.toFinset_card_of_nodup hn, hl])
  intro p
  apply List.mem_toFinset.mp
  rw [he]
  exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩

def Includes {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (S : List Code) : Prop :=
  ∀ c ∈ S, ∃ p ∈ H, code p = c

def Matches {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (S : List Code) : Prop :=
  ∀ p, p ∈ H ↔ code p ∈ S

theorem incl_of_matches {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {S : List Code}
    (h : Matches H S) (hv : ∀ c ∈ S, valid n c) : Includes H S := by
  intro c hc
  obtain ⟨p, hp⟩ := exists_code (hv c hc)
  exact ⟨p, (h p).2 (hp ▸ hc), hp⟩

theorem mem_of_includes {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {S : List Code}
    (h : Includes H S) {p : Equiv.Perm (Fin n)} (hp : code p ∈ S) : p ∈ H := by
  obtain ⟨q,hq,e⟩ := h _ hp
  exact code_inj e ▸ hq

def word {n : ℕ} (S : List Code) (w : List ℕ) : Code :=
  w.foldl (fun a i => comp a (S.getD i (code (1 : Equiv.Perm (Fin n))))) (code (1 : Equiv.Perm (Fin n)))

def words (n : ℕ) (S : List Code) (ws : List (List ℕ)) : List Code :=
  ws.map (word (n := n) S)

theorem word_mem {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {S : List Code}
    (h : Includes H S) (w : List ℕ) : ∃ p ∈ H, code p = word (n := n) S w := by
  unfold word
  apply List.foldlRecOn (motive := fun c => ∃ p ∈ H, code p = c)
  · exact ⟨1, H.one_mem, rfl⟩
  · rintro a ⟨p,hp,rfl⟩ i _
    by_cases hi : i < S.length
    · rw [List.getD_eq_getElem _ _ hi]
      obtain ⟨q,hq,hcode⟩ := h _ (List.getElem_mem hi)
      exact ⟨p*q, H.mul_mem hp hq, by rw [code_mul, hcode]⟩
    · rw [List.getD_eq_default _ _ (by omega)]
      exact ⟨p*1,H.mul_mem hp H.one_mem,code_mul _ _⟩

theorem words_mem {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {S : List Code}
    (h : Includes H S) (ws : List (List ℕ)) : Includes H (words n S ws) := by
  intro c hc
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hc
  exact word_mem h w

def coset (S : List Code) (g : Code) : List Code := S.map (comp g)

structure Ext (n : ℕ) (groups : List (List Code)) (S : List Code) where
  g : Code
  target : List Code
  genvalid : valid n g
  target_mem : target ∈ groups
  larger : S.length < target.length
  reach : ∀ (H : Subgroup (Equiv.Perm (Fin n))), Includes H (g :: S) → Includes H target

def mkExt {n : ℕ} {groups : List (List Code)} {S : List Code} (g : Code) (T : List Code)
    (ws : List (List ℕ)) (hg : valid n g) (ht : T ∈ groups) (hl : S.length < T.length)
    (hw : words n (g :: S) ws = T) : Ext n groups S :=
  ⟨g,T,hg,ht,hl,fun _H h => hw ▸ words_mem h ws⟩

theorem extend {n : ℕ} {U : List Code} {groups : List (List Code)} {S : List Code}
    (es : List (Ext n groups S))
    (hcover : List.Perm U (S ++ es.flatMap (fun e => coset S e.g)))
    (hU : ∀ p : Equiv.Perm (Fin n), code p ∈ U)
    (H : Subgroup (Equiv.Perm (Fin n))) (hS : Includes H S)
    (p : Equiv.Perm (Fin n)) (hp : p ∈ H) (hn : code p ∉ S) :
    ∃ T ∈ groups, S.length < T.length ∧ Includes H T := by
  have hm := hcover.mem_iff.mp (hU p)
  rcases List.mem_append.mp hm with hm | hm
  · exact (hn hm).elim
  obtain ⟨e,he,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨a,ha,hga⟩ := List.mem_map.mp hm
  obtain ⟨q,hq,hqa⟩ := hS a ha
  obtain ⟨g,hg⟩ := exists_code e.genvalid
  have e' : g*q = p := code_inj (by rw [code_mul,hg,hqa,hga])
  have hgH : g ∈ H := by
    have := H.mul_mem hp (H.inv_mem hq)
    rw [← e', mul_inv_cancel_right] at this
    exact this
  refine ⟨e.target,e.target_mem,e.larger,e.reach H ?_⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨g,hgH,hg⟩
  · exact hS c hc

theorem classify {n : ℕ} {groups : List (List Code)} {H : Subgroup (Equiv.Perm (Fin n))}
    (hstart : ∃ S ∈ groups, Includes H S)
    (hstep : ∀ S ∈ groups, Includes H S → ∀ p ∈ H, code p ∉ S →
      ∃ T ∈ groups, S.length < T.length ∧ Includes H T) :
    ∃ S ∈ groups, Matches H S := by
  classical
  let F := groups.toFinset.filter (Includes H)
  have hF : F.Nonempty := by
    obtain ⟨S,hs,hh⟩ := hstart
    exact ⟨S, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hs,hh⟩⟩
  obtain ⟨S,hSF,hmax⟩ := Finset.exists_max_image F List.length hF
  obtain ⟨hSm,hS⟩ := Finset.mem_filter.mp hSF
  have hSm' := List.mem_toFinset.mp hSm
  refine ⟨S,hSm',fun p => ⟨?_,mem_of_includes hS⟩⟩
  intro hp
  by_contra hn
  obtain ⟨T,ht,hlt,hT⟩ := hstep S hSm' hS p hp hn
  have := hmax T (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht,hT⟩)
  omega

def subgroup (n : ℕ) (gs : List Code) : Subgroup (Equiv.Perm (Fin n)) :=
  Subgroup.closure {p | code p ∈ gs}

theorem subgroup_matches {n : ℕ} (gs S : List Code) (ws : List (List ℕ))
    (hv : ∀ c ∈ gs, valid n c) (hw : words n gs ws = S)
    (h1 : code (1 : Equiv.Perm (Fin n)) ∈ S)
    (hstable : ∀ c ∈ gs, List.Perm (S.map (comp c)) S) :
    Matches (subgroup n gs) S := by
  have hgs : Includes (subgroup n gs) gs := by
    intro c hc
    obtain ⟨p,hp⟩ := exists_code (hv c hc)
    exact ⟨p,Subgroup.subset_closure (show code p ∈ gs by rwa [hp]),hp⟩
  have hS : Includes (subgroup n gs) S := hw ▸ words_mem hgs ws
  intro p
  refine ⟨?_,mem_of_includes hS⟩
  intro hp
  unfold subgroup at hp
  induction hp using Subgroup.closure_induction_left with
  | one => exact h1
  | mul_left x hx y hy ih =>
    rw [code_mul]
    exact (hstable (code x) hx).mem_iff.mp (List.mem_map.mpr ⟨code y,ih,rfl⟩)
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨c,hc,he⟩ := List.mem_map.mp ((hstable (code x) hx).mem_iff.mpr ih)
    obtain ⟨q,hq,hqcode⟩ := hS c hc
    have he' : x*q = y := code_inj (by rw [code_mul,hqcode,he])
    rw [← he', inv_mul_cancel_left, hqcode]
    exact hc

def transcode (n : ℕ) (S : List Code) : Prop :=
  ∀ y ∈ List.range n, y ∈ S.map (fun c => c.headD 0)

instance (n : ℕ) (S : List Code) : Decidable (transcode n S) :=
  inferInstanceAs (Decidable (∀ y ∈ List.range n, y ∈ S.map _))

theorem code_head {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Fin n)) :
    (code p).headD 0 = (p ⟨0,hn⟩).val := by
  have he : (code p)[0]? = some (p ⟨0,hn⟩).val := by simp [code, hn]
  cases h : code p <;> simp_all

theorem trans_iff {n : ℕ} (hn : 0 < n) {H : Subgroup (Equiv.Perm (Fin n))} {S : List Code}
    (hm : Matches H S) (hv : ∀ c ∈ S, valid n c) :
    TransitiveSubgroup n H ↔ transcode n S := by
  constructor
  · intro ht y hy
    have hy' := List.mem_range.mp hy
    obtain ⟨p,hp,he⟩ := ht ⟨0,hn⟩ ⟨y,hy'⟩
    exact List.mem_map.mpr ⟨code p,(hm p).1 hp,by rw [code_head hn,he]⟩
  · intro ht x y
    have horb : ∀ z : Fin n, ∃ p ∈ H, p ⟨0,hn⟩ = z := by
      intro z
      obtain ⟨c,hc,he⟩ := List.mem_map.mp (ht z.val (List.mem_range.mpr z.isLt))
      obtain ⟨p,hp⟩ := exists_code (hv c hc)
      refine ⟨p,(hm p).mpr (by rwa [hp]),Fin.ext ?_⟩
      rwa [← code_head hn,hp]
    obtain ⟨p,hp,ep⟩ := horb x
    obtain ⟨q,hq,eq⟩ := horb y
    refine ⟨q*p⁻¹,H.mul_mem hq (H.inv_mem hp),?_⟩
    rw [Equiv.Perm.mul_apply,← ep]
    simpa using eq

theorem matches_card {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {S : List Code}
    (hm : Matches H S) (hv : ∀ c ∈ S, valid n c) (hnd : S.Nodup) : Nat.card H = S.length := by
  classical
  let f : H → {c // c ∈ S} := fun p => ⟨code p.1,(hm p.1).mp p.2⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      exact Subtype.ext (code_inj (congrArg Subtype.val h))
    · intro c
      obtain ⟨p,hp⟩ := exists_code (hv _ c.2)
      exact ⟨⟨p,(hm p).mpr (hp ▸ c.2)⟩,Subtype.ext hp⟩
  let e : {c // c ∈ S} ≃ ↥S.toFinset := Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm)
  rw [Nat.card_congr (Equiv.ofBijective f hf), Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_coe, List.toFinset_card_of_nodup hnd]

theorem conjugate_codes {n : ℕ} {H K : Subgroup (Equiv.Perm (Fin n))} {S T : List Code}
    (hS : Matches H S) (hT : Matches K T) (hv : ∀ c ∈ S, valid n c)
    (g gi : Code) (hg : valid n g) (hgi : valid n gi) (hi : comp g gi = code (1 : Equiv.Perm (Fin n)))
    (hm : List.Perm (S.map (fun c => comp (comp g c) gi)) T) :
    ∃ z : Equiv.Perm (Fin n), Subgroup.map (MulAut.conj z) H = K := by
  obtain ⟨z,hz⟩ := exists_code hg
  obtain ⟨zi,hzi⟩ := exists_code hgi
  have he : z*zi=1 := code_inj (by rw [code_mul,hz,hzi,hi])
  have hzinv : z⁻¹=zi := by rw [← mul_one z⁻¹,← he,inv_mul_cancel_left]
  refine ⟨z,Subgroup.ext fun p => ?_⟩
  rw [Subgroup.mem_map,hT]
  constructor
  · rintro ⟨q,hq,rfl⟩
    apply hm.mem_iff.mp
    exact List.mem_map.mpr ⟨code q,(hS q).mp hq,by simp [MulAut.conj_apply, code_mul,hz,hzinv,hzi]⟩
  · intro hp
    obtain ⟨c,hc,hcp⟩ := List.mem_map.mp (hm.mem_iff.mpr hp)
    obtain ⟨q,hq⟩ := exists_code (hv c hc)
    exact ⟨q,(hS q).mpr (by rwa [hq]),code_inj (by simpa [MulAut.conj_apply,code_mul,hz,hq,hzinv,hzi] using hcp)⟩

end OMA.AuxStep
namespace OMA.AuxStep
open OMA.S_oeis_a002106
def s4_0 : List Code := [[0,1,2,3]]
def s4_1 : List Code := [[0,1,2,3],[0,1,3,2]]
def s4_2 : List Code := [[0,1,2,3],[0,2,1,3]]
def s4_3 : List Code := [[0,1,2,3],[0,2,3,1],[0,3,1,2]]
def s4_4 : List Code := [[0,1,2,3],[0,3,2,1]]
def s4_5 : List Code := [[0,1,2,3],[1,0,2,3]]
def s4_6 : List Code := [[0,1,2,3],[1,0,3,2]]
def s4_7 : List Code := [[0,1,2,3],[1,2,0,3],[2,0,1,3]]
def s4_8 : List Code := [[0,1,2,3],[1,2,3,0],[2,3,0,1],[3,0,1,2]]
def s4_9 : List Code := [[0,1,2,3],[1,3,0,2],[2,0,3,1],[3,2,1,0]]
def s4_10 : List Code := [[0,1,2,3],[1,3,2,0],[3,0,2,1]]
def s4_11 : List Code := [[0,1,2,3],[2,1,0,3]]
def s4_12 : List Code := [[0,1,2,3],[2,1,3,0],[3,1,0,2]]
def s4_13 : List Code := [[0,1,2,3],[2,3,0,1]]
def s4_14 : List Code := [[0,1,2,3],[1,0,3,2],[2,3,1,0],[3,2,0,1]]
def s4_15 : List Code := [[0,1,2,3],[3,1,2,0]]
def s4_16 : List Code := [[0,1,2,3],[3,2,1,0]]
def s4_17 : List Code := [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1]]
def s4_18 : List Code := [[0,1,2,3],[0,1,3,2],[1,0,2,3],[1,0,3,2]]
def s4_19 : List Code := [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],[1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],[2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]
def s4_20 : List Code := [[0,1,2,3],[0,1,3,2],[2,1,0,3],[2,1,3,0],[3,1,0,2],[3,1,2,0]]
def s4_21 : List Code := [[0,1,2,3],[0,1,3,2],[1,0,2,3],[1,0,3,2],[2,3,0,1],[2,3,1,0],[3,2,0,1],[3,2,1,0]]
def s4_22 : List Code := [[0,1,2,3],[0,2,1,3],[1,0,2,3],[1,2,0,3],[2,0,1,3],[2,1,0,3]]
def s4_23 : List Code := [[0,1,2,3],[0,2,1,3],[1,0,3,2],[1,3,0,2],[2,0,3,1],[2,3,0,1],[3,1,2,0],[3,2,1,0]]
def s4_24 : List Code := [[0,1,2,3],[0,2,1,3],[3,1,2,0],[3,2,1,0]]
def s4_25 : List Code := [[0,1,2,3],[0,2,3,1],[0,3,1,2],[1,0,3,2],[1,2,0,3],[1,3,2,0],[2,0,1,3],[2,1,3,0],[2,3,0,1],[3,0,2,1],[3,1,0,2],[3,2,1,0]]
def s4_26 : List Code := [[0,1,2,3],[0,3,2,1],[1,0,2,3],[1,3,2,0],[3,0,2,1],[3,1,2,0]]
def s4_27 : List Code := [[0,1,2,3],[0,3,2,1],[1,0,3,2],[1,2,3,0],[2,1,0,3],[2,3,0,1],[3,0,1,2],[3,2,1,0]]
def s4_28 : List Code := [[0,1,2,3],[0,3,2,1],[2,1,0,3],[2,3,0,1]]
def s4_29 : List Code := [[0,1,2,3],[1,0,3,2],[2,3,0,1],[3,2,1,0]]
def U4 : List Code := s4_19
def groups4 : List (List Code) := [s4_0,s4_1,s4_2,s4_3,s4_4,s4_5,s4_6,s4_7,s4_8,s4_9,s4_10,s4_11,s4_12,s4_13,s4_14,s4_15,s4_16,s4_17,s4_18,s4_19,s4_20,s4_21,s4_22,s4_23,s4_24,s4_25,s4_26,s4_27,s4_28,s4_29]
theorem validU4 : ∀ c ∈ U4, valid 4 c := by decide
theorem fullU4 : ∀ p : Equiv.Perm (Fin 4), code p ∈ U4 :=
  full_codes U4 validU4 (by decide) (by decide)
def e4_0_1 : Ext 4 groups4 s4_0 :=
  mkExt [0,1,3,2] s4_1 [[],[0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_2 : Ext 4 groups4 s4_0 :=
  mkExt [0,2,1,3] s4_2 [[],[0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_3 : Ext 4 groups4 s4_0 :=
  mkExt [0,2,3,1] s4_3 [[],[0],[0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_4 : Ext 4 groups4 s4_0 :=
  mkExt [0,3,1,2] s4_3 [[],[0,0],[0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_5 : Ext 4 groups4 s4_0 :=
  mkExt [0,3,2,1] s4_4 [[],[0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_6 : Ext 4 groups4 s4_0 :=
  mkExt [1,0,2,3] s4_5 [[],[0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_7 : Ext 4 groups4 s4_0 :=
  mkExt [1,0,3,2] s4_6 [[],[0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_8 : Ext 4 groups4 s4_0 :=
  mkExt [1,2,0,3] s4_7 [[],[0],[0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_9 : Ext 4 groups4 s4_0 :=
  mkExt [1,2,3,0] s4_8 [[],[0],[0,0],[0,0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_10 : Ext 4 groups4 s4_0 :=
  mkExt [1,3,0,2] s4_9 [[],[0],[0,0,0],[0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_11 : Ext 4 groups4 s4_0 :=
  mkExt [1,3,2,0] s4_10 [[],[0],[0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_12 : Ext 4 groups4 s4_0 :=
  mkExt [2,0,1,3] s4_7 [[],[0,0],[0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_13 : Ext 4 groups4 s4_0 :=
  mkExt [2,0,3,1] s4_9 [[],[0,0,0],[0],[0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_14 : Ext 4 groups4 s4_0 :=
  mkExt [2,1,0,3] s4_11 [[],[0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_15 : Ext 4 groups4 s4_0 :=
  mkExt [2,1,3,0] s4_12 [[],[0],[0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_16 : Ext 4 groups4 s4_0 :=
  mkExt [2,3,0,1] s4_13 [[],[0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_17 : Ext 4 groups4 s4_0 :=
  mkExt [2,3,1,0] s4_14 [[],[0,0],[0],[0,0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_18 : Ext 4 groups4 s4_0 :=
  mkExt [3,0,1,2] s4_8 [[],[0,0,0],[0,0],[0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_19 : Ext 4 groups4 s4_0 :=
  mkExt [3,0,2,1] s4_10 [[],[0,0],[0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_20 : Ext 4 groups4 s4_0 :=
  mkExt [3,1,0,2] s4_12 [[],[0,0],[0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_21 : Ext 4 groups4 s4_0 :=
  mkExt [3,1,2,0] s4_15 [[],[0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_22 : Ext 4 groups4 s4_0 :=
  mkExt [3,2,0,1] s4_14 [[],[0,0],[0,0,0],[0]] (by decide) (by decide) (by decide) (by decide)
def e4_0_23 : Ext 4 groups4 s4_0 :=
  mkExt [3,2,1,0] s4_16 [[],[0]] (by decide) (by decide) (by decide) (by decide)
def es4_0 : List (Ext 4 groups4 s4_0) := [e4_0_1,e4_0_2,e4_0_3,e4_0_4,e4_0_5,e4_0_6,e4_0_7,e4_0_8,e4_0_9,e4_0_10,e4_0_11,e4_0_12,e4_0_13,e4_0_14,e4_0_15,e4_0_16,e4_0_17,e4_0_18,e4_0_19,e4_0_20,e4_0_21,e4_0_22,e4_0_23]
theorem cover4_0 : List.Perm U4 (s4_0 ++ es4_0.flatMap (fun e => coset s4_0 e.g)) := by decide
def e4_1_2 : Ext 4 groups4 s4_1 :=
  mkExt [0,2,1,3] s4_17 [[],[2],[0],[0,2],[2,0],[0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_1_4 : Ext 4 groups4 s4_1 :=
  mkExt [0,3,1,2] s4_17 [[],[2],[2,0],[0,0],[0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_1_6 : Ext 4 groups4 s4_1 :=
  mkExt [1,0,2,3] s4_18 [[],[2],[0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_1_8 : Ext 4 groups4 s4_1 :=
  mkExt [1,2,0,3] s4_19 [[],[2],[2,0,0,2,0,2],[2,0,0,2,0],[0,0,2,0,2],[0,0,2,0],[0,2,0,0,2,0,2],[0,2,0,0,2,0],[0],[0,2],[2,0],[2,0,2],[0,0],[0,0,2],[2,0,2,0,0,2],[2,0,2,0,0],[0,2,0,2],[0,2,0],[2,0,0],[2,0,0,2],[0,2,0,0,2],[0,2,0,0],[0,0,2,0,0],[2,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_1_10 : Ext 4 groups4 s4_1 :=
  mkExt [1,3,0,2] s4_19 [[],[2],[0,2,0,0,2],[0,2,0,0],[0,0,0,2,0,2],[0,0,0,2,0],[0,0,2,0,0],[0,0,2,0,0,2],[2,0],[2,0,2],[0],[0,2],[0,0,0,2],[0,0,0],[0,0,2,0,2],[0,0,2,0],[2,0,0,2],[2,0,0],[0,2,0],[0,2,0,2],[0,0,0,2,0,0],[2,0,0,2,0],[0,0,2],[0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_1_12 : Ext 4 groups4 s4_1 :=
  mkExt [2,0,1,3] s4_19 [[],[2],[2,0,2,0,0,2],[2,0,2,0,0],[0,2,0,0,2],[0,2,0,0],[0,2,0,0,2,0,2],[0,2,0,0,2,0],[0,0],[0,0,2],[2,0,0],[2,0,0,2],[0],[0,2],[2,0,0,2,0,2],[2,0,0,2,0],[2,0,2,0],[0,0,2,0,0],[2,0],[2,0,2],[0,0,2,0,2],[0,0,2,0],[0,2,0],[0,2,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_1_14 : Ext 4 groups4 s4_1 :=
  mkExt [2,1,0,3] s4_20 [[],[2],[0],[0,2],[2,0],[0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_1_16 : Ext 4 groups4 s4_1 :=
  mkExt [2,3,0,1] s4_21 [[],[2],[0,2,0],[0,2,0,2],[0],[0,2],[2,0],[2,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_1_18 : Ext 4 groups4 s4_1 :=
  mkExt [3,0,1,2] s4_19 [[],[2],[0,0,2,0,2],[0,0,2,0],[0,0,0,2,0,0],[2,0,0,2,0],[0,0,2,0,0],[0,0,2,0,0,2],[0,0,0,2],[0,0,0],[0,2,0],[0,2,0,2],[2,0],[2,0,2],[0,2,0,0,2],[0,2,0,0],[0,0],[0,0,2],[0],[0,2],[0,0,0,2,0,2],[0,0,0,2,0],[2,0,0],[2,0,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_1_20 : Ext 4 groups4 s4_1 :=
  mkExt [3,1,0,2] s4_20 [[],[2],[2,0],[0,0],[0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_1_22 : Ext 4 groups4 s4_1 :=
  mkExt [3,2,0,1] s4_21 [[],[2],[0,0,2],[0,0],[2,0],[0,0,0],[0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def es4_1 : List (Ext 4 groups4 s4_1) := [e4_1_2,e4_1_4,e4_1_6,e4_1_8,e4_1_10,e4_1_12,e4_1_14,e4_1_16,e4_1_18,e4_1_20,e4_1_22]
theorem cover4_1 : List.Perm U4 (s4_1 ++ es4_1.flatMap (fun e => coset s4_1 e.g)) := by decide
def e4_2_1 : Ext 4 groups4 s4_2 :=
  mkExt [0,1,3,2] s4_17 [[],[0],[2],[2,0],[0,2],[0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_2_3 : Ext 4 groups4 s4_2 :=
  mkExt [0,2,3,1] s4_17 [[],[2,0],[2],[0],[0,0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_2_6 : Ext 4 groups4 s4_2 :=
  mkExt [1,0,2,3] s4_22 [[],[2],[0],[0,2],[2,0],[0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_2_7 : Ext 4 groups4 s4_2 :=
  mkExt [1,0,3,2] s4_23 [[],[2],[0],[0,2],[2,0],[2,0,2],[0,2,0],[0,2,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_2_9 : Ext 4 groups4 s4_2 :=
  mkExt [1,2,3,0] s4_19 [[],[0,0,2,0,2],[2],[0,0,0,2,0,0],[0,0,2,0],[2,0,0,2,0],[0,0,0,2,0],[2,0,0,2],[0,0,0,2,0,2],[0],[2,0,0],[0,2],[0,2,0,0],[0,0,2],[0,2,0,0,2],[2,0],[0,0],[2,0,2],[0,0,0],[0,2,0,2],[0,0,0,2],[0,0,2,0,0],[0,2,0],[0,0,2,0,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_2_12 : Ext 4 groups4 s4_2 :=
  mkExt [2,0,1,3] s4_22 [[],[2],[2,0],[0,0],[0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_2_13 : Ext 4 groups4 s4_2 :=
  mkExt [2,0,3,1] s4_23 [[],[2],[2,0],[0,0,0],[0],[0,2],[0,0,2],[0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_2_15 : Ext 4 groups4 s4_2 :=
  mkExt [2,1,3,0] s4_19 [[],[2,0,2,0,0,2],[2],[0,2,0,0,2],[2,0,2,0,0],[0,2,0,0],[0,0,2,0],[0,2,0,2],[0,0,2,0,2],[2,0],[0,2,0],[2,0,2],[2,0,0,2,0],[0,0,2,0,0],[2,0,0,2,0,2],[0],[2,0,2,0],[0,2],[0,0,2],[2,0,0,2],[0,0],[0,2,0,0,2,0,2],[2,0,0],[0,2,0,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_2_18 : Ext 4 groups4 s4_2 :=
  mkExt [3,0,1,2] s4_19 [[],[0,0,0,2,0],[2],[0,2,0,0],[0,0,0,2,0,2],[0,2,0,0,2],[0,0,2,0,2],[2,0,0,2],[0,0,2,0],[0,0,0],[2,0,0],[0,0,0,2],[0,0,0,2,0,0],[0,0,2],[2,0,0,2,0],[0,2,0,2],[0,0],[0,2,0],[0],[2,0],[0,2],[0,0,2,0,0],[2,0,2],[0,0,2,0,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_2_19 : Ext 4 groups4 s4_2 :=
  mkExt [3,0,2,1] s4_19 [[],[0,0,2,0],[2],[2,0,0,2,0],[0,0,2,0,2],[2,0,0,2,0,2],[2,0,2,0,0,2],[0,2,0,2],[2,0,2,0,0],[0,0,2],[0,2,0],[0,0],[0,2,0,0,2],[0,0,2,0,0],[0,2,0,0],[2,0,0,2],[2,0,2,0],[2,0,0],[2,0],[0],[2,0,2],[0,2,0,0,2,0,2],[0,2],[0,2,0,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_2_21 : Ext 4 groups4 s4_2 :=
  mkExt [3,1,2,0] s4_24 [[],[2],[0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def es4_2 : List (Ext 4 groups4 s4_2) := [e4_2_1,e4_2_3,e4_2_6,e4_2_7,e4_2_9,e4_2_12,e4_2_13,e4_2_15,e4_2_18,e4_2_19,e4_2_21]
theorem cover4_2 : List.Perm U4 (s4_2 ++ es4_2.flatMap (fun e => coset s4_2 e.g)) := by decide
def e4_3_1 : Ext 4 groups4 s4_3 :=
  mkExt [0,1,3,2] s4_17 [[],[0],[0,3],[2],[3],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_3_6 : Ext 4 groups4 s4_3 :=
  mkExt [1,0,2,3] s4_19 [[],[0,2,0,3,0,2],[0,2,0,3,0],[2],[3],[0,3,0,2,0],[0],[2,0,3,0,2],[2,0,3,0],[0,2],[0,3],[3,0,2,0],[0,2,0,3],[2,0],[2,0,3],[0,2,0],[0,2,0,2],[2,0,2],[3,0],[0,3,0,2],[0,3,0],[3,0,2],[3,0,3],[0,3,0,3]] (by decide) (by decide) (by decide) (by decide)
def e4_3_7 : Ext 4 groups4 s4_3 :=
  mkExt [1,0,3,2] s4_25 [[],[2],[3],[0],[0,3],[0,2],[2,0],[0,3,0],[2,0,3],[3,0],[0,2,0],[3,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_3_12 : Ext 4 groups4 s4_3 :=
  mkExt [2,0,1,3] s4_25 [[],[2],[3],[3,0],[0,0],[0,0,3],[0],[0,2],[0,3],[2,0],[2,0,3],[0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_3_13 : Ext 4 groups4 s4_3 :=
  mkExt [2,0,3,1] s4_19 [[],[0,2,0,0],[0,0,2,0,2],[2],[3],[0,0,2,0],[3,0],[0,2,0,2],[0,2,0],[3,0,2],[0,0,0],[2,0,0],[3,0,0,3],[0],[0,3],[3,0,0],[2,0,2,0],[0,2],[2,0],[0,0,3],[0,0,2],[2,0,2],[2,0,3],[0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_3_18 : Ext 4 groups4 s4_3 :=
  mkExt [3,0,1,2] s4_19 [[],[0,3,0,0],[0,0,3,0],[2],[3],[0,0,3,0,3],[2,0],[0,3,0,3],[3,0,0],[0,0,0],[2,0,3],[0,3,0],[0,0,2],[3,0],[3,0,3],[0,0,3],[0,0],[3,0,2],[0],[2,0,0,2],[2,0,0],[0,2],[0,3],[2,0,0,3]] (by decide) (by decide) (by decide) (by decide)
def e4_3_19 : Ext 4 groups4 s4_3 :=
  mkExt [3,0,2,1] s4_25 [[],[2],[3],[2,0],[0,0,2],[0,0],[3,0],[2,0,0],[0,3,0],[0],[0,3],[0,2]] (by decide) (by decide) (by decide) (by decide)
def es4_3 : List (Ext 4 groups4 s4_3) := [e4_3_1,e4_3_6,e4_3_7,e4_3_12,e4_3_13,e4_3_18,e4_3_19]
theorem cover4_3 : List.Perm U4 (s4_3 ++ es4_3.flatMap (fun e => coset s4_3 e.g)) := by decide
def e4_4_1 : Ext 4 groups4 s4_4 :=
  mkExt [0,1,3,2] s4_17 [[],[0],[0,2,0],[0,2],[2,0],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_4_2 : Ext 4 groups4 s4_4 :=
  mkExt [0,2,1,3] s4_17 [[],[0,2,0],[0],[2,0],[0,2],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_4_6 : Ext 4 groups4 s4_4 :=
  mkExt [1,0,2,3] s4_26 [[],[2],[0],[0,2],[2,0],[0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_4_7 : Ext 4 groups4 s4_4 :=
  mkExt [1,0,3,2] s4_27 [[],[2],[0],[0,2],[0,2,0],[0,2,0,2],[2,0],[2,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_4_8 : Ext 4 groups4 s4_4 :=
  mkExt [1,2,0,3] s4_19 [[],[0,2,0,0],[2,0,2,0,0,2],[0,2,0,0,2],[2,0,2,0,0],[2],[2,0,0,2,0,2],[2,0,2,0],[0],[0,0,2,0,0],[0,2],[2,0,0,2,0],[0,0],[2,0,0],[0,2,0,0,2,0,2],[2,0,0,2],[0,2,0,0,2,0],[0,0,2],[0,2,0],[0,0,2,0,2],[2,0,2],[0,0,2,0],[2,0],[0,2,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_4_12 : Ext 4 groups4 s4_4 :=
  mkExt [2,0,1,3] s4_19 [[],[0,0,2,0],[2,0,0,2,0,2],[0,0,2,0,2],[2,0,0,2,0],[2],[2,0,2,0,0,2],[0,2,0,2],[0,0],[0,2,0],[0,0,2],[2,0,2,0,0],[0],[2,0],[0,2,0,0,2,0,2],[2,0,2],[0,2,0,0,2,0],[0,2],[0,0,2,0,0],[0,2,0,0,2],[2,0,0,2],[0,2,0,0],[2,0,0],[2,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_4_13 : Ext 4 groups4 s4_4 :=
  mkExt [2,0,3,1] s4_19 [[],[0,0,0,2,0],[0,2,0,0,2],[0,0,0,2,0,2],[0,2,0,0],[2],[0,0,2,0,2],[2,0,0,2],[0,0,0,2],[2,0,0],[0,0,0],[0,0,2,0],[2,0],[0],[0,0,2,0,0],[0,2],[0,0,2,0,0,2],[2,0,2],[0,0,2],[0,0,0,2,0,0],[0,2,0,2],[2,0,0,2,0],[0,2,0],[0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_4_14 : Ext 4 groups4 s4_4 :=
  mkExt [2,1,0,3] s4_28 [[],[2],[0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_4_18 : Ext 4 groups4 s4_4 :=
  mkExt [3,0,1,2] s4_27 [[],[2],[2,0],[0,0,0],[0,0,2],[0,0],[0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_4_19 : Ext 4 groups4 s4_4 :=
  mkExt [3,0,2,1] s4_26 [[],[2],[2,0],[0,0],[0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_4_20 : Ext 4 groups4 s4_4 :=
  mkExt [3,1,0,2] s4_19 [[],[2,0,2,0,0,2],[0,2,0,0],[2,0,2,0,0],[0,2,0,0,2],[2],[0,0,2,0],[0,2,0,2],[2,0,2],[0,2,0],[2,0],[0,0,2,0,2],[2,0,0,2],[0,0,2],[0,2,0,0,2,0,2],[0,0],[0,2,0,0,2,0],[2,0,0],[0,0,2,0,0],[2,0,0,2,0],[0],[2,0,0,2,0,2],[0,2],[2,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def es4_4 : List (Ext 4 groups4 s4_4) := [e4_4_1,e4_4_2,e4_4_6,e4_4_7,e4_4_8,e4_4_12,e4_4_13,e4_4_14,e4_4_18,e4_4_19,e4_4_20]
theorem cover4_4 : List.Perm U4 (s4_4 ++ es4_4.flatMap (fun e => coset s4_4 e.g)) := by decide
def e4_5_1 : Ext 4 groups4 s4_5 :=
  mkExt [0,1,3,2] s4_18 [[],[0],[2],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_5_2 : Ext 4 groups4 s4_5 :=
  mkExt [0,2,1,3] s4_22 [[],[0],[2],[2,0],[0,2],[0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_5_3 : Ext 4 groups4 s4_5 :=
  mkExt [0,2,3,1] s4_19 [[],[0,2,0,0,2,0,2],[2,0,2,0,0,2],[0],[0,0],[2,0,0,2,0,2],[2],[0,2,0,0,2,0],[0,2,0,0,2],[2,0],[2,0,0],[0,0,2,0,2],[2,0,2,0,0],[0,2],[0,2,0,0],[2,0,2],[2,0,2,0],[0,2,0],[0,0,2],[2,0,0,2,0],[2,0,0,2],[0,0,2,0],[0,0,2,0,0],[0,2,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_5_4 : Ext 4 groups4 s4_5 :=
  mkExt [0,3,1,2] s4_19 [[],[0,2,0,0,2,0,2],[2,0,0,2,0,2],[0,0],[0],[2,0,2,0,0,2],[2],[0,2,0,0,2,0],[0,0,2,0,2],[2,0,0],[2,0],[0,2,0,0,2],[2,0,0,2,0],[0,0,2],[0,0,2,0],[2,0,0,2],[0,2,0,2],[0,0,2,0,0],[0,2],[2,0,2,0,0],[2,0,2],[0,2,0,0],[0,2,0],[2,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_5_5 : Ext 4 groups4 s4_5 :=
  mkExt [0,3,2,1] s4_26 [[],[0],[2],[2,0],[0,2],[0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_5_8 : Ext 4 groups4 s4_5 :=
  mkExt [1,2,0,3] s4_22 [[],[2,0],[2],[0],[0,0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_5_9 : Ext 4 groups4 s4_5 :=
  mkExt [1,2,3,0] s4_19 [[],[0,0,2,0,0],[0,0,2,0,2],[2,0],[0,0,0,2],[0,2,0,0,2],[2],[0,0,2,0,0,2],[0,0,0,2,0,0],[0],[0,2,0],[0,0,0,2,0,2],[0,0,2,0],[2,0,2],[2,0,0,2,0],[0,2],[0,0],[2,0,0],[0,0,0],[0,2,0,0],[0,2,0,2],[0,0,0,2,0],[0,0,2],[2,0,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_5_10 : Ext 4 groups4 s4_5 :=
  mkExt [1,3,0,2] s4_19 [[],[0,0,2,0,0],[0,2,0,0,2],[0,0,0,2],[2,0],[0,0,2,0,2],[2],[0,0,2,0,0,2],[0,0,0,2,0,2],[0,2,0],[0],[0,0,0,2,0,0],[0,2,0,0],[0,0,0],[0,0,0,2,0],[0,2,0,2],[2,0,0,2],[0,0,2],[2,0,2],[0,0,2,0],[0,2],[2,0,0,2,0],[2,0,0],[0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_5_11 : Ext 4 groups4 s4_5 :=
  mkExt [1,3,2,0] s4_26 [[],[2,0],[2],[0],[0,0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_5_16 : Ext 4 groups4 s4_5 :=
  mkExt [2,3,0,1] s4_21 [[],[0,2,0],[2],[0,2,0,2],[0],[2,0],[0,2],[2,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_5_17 : Ext 4 groups4 s4_5 :=
  mkExt [2,3,1,0] s4_21 [[],[0,0,2],[2],[0,0],[2,0],[0],[0,0,0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def es4_5 : List (Ext 4 groups4 s4_5) := [e4_5_1,e4_5_2,e4_5_3,e4_5_4,e4_5_5,e4_5_8,e4_5_9,e4_5_10,e4_5_11,e4_5_16,e4_5_17]
theorem cover4_5 : List.Perm U4 (s4_5 ++ es4_5.flatMap (fun e => coset s4_5 e.g)) := by decide
def e4_6_1 : Ext 4 groups4 s4_6 :=
  mkExt [0,1,3,2] s4_18 [[],[0],[0,2],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_6_2 : Ext 4 groups4 s4_6 :=
  mkExt [0,2,1,3] s4_23 [[],[0],[2],[2,0],[0,2],[0,2,0],[2,0,2],[0,2,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_6_3 : Ext 4 groups4 s4_6 :=
  mkExt [0,2,3,1] s4_25 [[],[0],[0,0],[2],[2,0,0],[2,0],[0,2],[0,2,0],[0,2,0,0],[0,0,2],[2,0,2],[0,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_6_4 : Ext 4 groups4 s4_6 :=
  mkExt [0,3,1,2] s4_25 [[],[0,0],[0],[2],[2,0],[2,0,0],[0,0,2],[2,0,2],[0,0,2,0],[0,2],[0,2,0],[0,2,0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_6_5 : Ext 4 groups4 s4_6 :=
  mkExt [0,3,2,1] s4_27 [[],[0],[2],[2,0],[2,0,2],[0,2,0,2],[0,2],[0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_6_8 : Ext 4 groups4 s4_6 :=
  mkExt [1,2,0,3] s4_25 [[],[0,0,2],[2,0],[2],[0],[0,2,0],[0,0],[0,2],[0,0,2,0],[2,0,2],[2,0,0],[0,2,0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_6_9 : Ext 4 groups4 s4_6 :=
  mkExt [1,2,3,0] s4_27 [[],[2,0],[2],[0],[0,2],[0,0],[0,0,0],[0,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_6_10 : Ext 4 groups4 s4_6 :=
  mkExt [1,3,0,2] s4_23 [[],[2,0],[2],[0],[0,0,0],[0,0,2],[0,2],[0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_6_11 : Ext 4 groups4 s4_6 :=
  mkExt [1,3,2,0] s4_25 [[],[2,0],[0,0,2],[2],[0,2,0],[0],[2,0,2],[2,0,0],[0,2,0,0],[0,0],[0,2],[0,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_6_16 : Ext 4 groups4 s4_6 :=
  mkExt [2,3,0,1] s4_29 [[],[2],[0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_6_17 : Ext 4 groups4 s4_6 :=
  mkExt [2,3,1,0] s4_14 [[],[2],[0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def es4_6 : List (Ext 4 groups4 s4_6) := [e4_6_1,e4_6_2,e4_6_3,e4_6_4,e4_6_5,e4_6_8,e4_6_9,e4_6_10,e4_6_11,e4_6_16,e4_6_17]
theorem cover4_6 : List.Perm U4 (s4_6 ++ es4_6.flatMap (fun e => coset s4_6 e.g)) := by decide
def e4_7_1 : Ext 4 groups4 s4_7 :=
  mkExt [0,1,3,2] s4_19 [[],[0],[0,3,0,2,0],[0,3,0,2],[3,0,2,0],[3,0,2],[0,2,0,3,0,2],[2,0,3,0,2],[2],[2,0],[0,2],[0,2,0],[3],[3,0],[0,2,0,3,0],[0,2,0,3],[0,3,0,3],[2,0,2],[0,3],[0,3,0],[2,0,3,0],[2,0,3],[3,0,3],[0,2,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_7_2 : Ext 4 groups4 s4_7 :=
  mkExt [0,2,1,3] s4_22 [[],[0],[0,3],[2],[3],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_7_3 : Ext 4 groups4 s4_7 :=
  mkExt [0,2,3,1] s4_25 [[],[0],[0,0],[2,0],[2],[2,0,0],[3],[3,0],[0,2],[0,3],[0,0,2],[0,3,0]] (by decide) (by decide) (by decide) (by decide)
def e4_7_4 : Ext 4 groups4 s4_7 :=
  mkExt [0,3,1,2] s4_25 [[],[0,0],[0],[0,3],[2],[2,0],[3],[2,0,3],[3,0],[0,0,3],[0,2],[0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_7_5 : Ext 4 groups4 s4_7 :=
  mkExt [0,3,2,1] s4_19 [[],[2,0,3],[0,2,0,3,0],[2,0,3,0],[0,2,0,3],[0],[0,3,0,2,0],[0,2,0,2],[2],[3,0,3],[2,0],[0,3,0,2],[3],[0,3],[0,2,0,3,0,2],[0,3,0],[2,0,3,0,2],[3,0],[2,0,2],[3,0,2,0],[0,2,0],[3,0,2],[0,2],[0,3,0,3]] (by decide) (by decide) (by decide) (by decide)
def e4_7_9 : Ext 4 groups4 s4_7 :=
  mkExt [1,2,3,0] s4_19 [[],[3,0],[0,0,2,0],[0,0,3],[2,0,0],[2,0,2],[0,2,0,0],[0,2,0,2],[2],[0],[3,0,2],[3,0,0],[3],[2,0],[0,0,2,0,2],[3,0,0,3],[0,0],[0,2],[0,0,0],[0,0,2],[0,2,0],[0,3],[2,0,3],[2,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_7_11 : Ext 4 groups4 s4_7 :=
  mkExt [1,3,2,0] s4_25 [[],[0,0,2],[3,0],[0,3,0],[2],[0],[3],[0,3],[2,0],[0,0],[2,0,0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def es4_7 : List (Ext 4 groups4 s4_7) := [e4_7_1,e4_7_2,e4_7_3,e4_7_4,e4_7_5,e4_7_9,e4_7_11]
theorem cover4_7 : List.Perm U4 (s4_7 ++ es4_7.flatMap (fun e => coset s4_7 e.g)) := by decide
def e4_8_1 : Ext 4 groups4 s4_8 :=
  mkExt [0,1,3,2] s4_19 [[],[0],[4,0,2],[3,0,4],[2,0,3],[0,3,0,4],[3,0,3],[0,3,0,3],[2,0],[2],[0,2,0],[0,2],[0,4],[0,4,0],[0,3,0,2],[4,0,3],[3],[3,0],[4],[4,0],[3,0,2],[2,0,4],[0,3],[0,3,0]] (by decide) (by decide) (by decide) (by decide)
def e4_8_2 : Ext 4 groups4 s4_8 :=
  mkExt [0,2,1,3] s4_19 [[],[2,0,4],[0],[4,0,3],[3,0,2],[0,3,0,2],[4,0,2],[0,3,0],[3,0,4],[2],[0,3],[2,0],[2,0,3],[3,0],[0,3,0,4],[0,2],[3],[0,2,0],[4],[0,4],[4,0],[3,0,3],[0,4,0],[0,3,0,3]] (by decide) (by decide) (by decide) (by decide)
def e4_8_3 : Ext 4 groups4 s4_8 :=
  mkExt [0,2,3,1] s4_19 [[],[3,0,2],[2,0,3],[0],[0,0],[0,2,0,3],[0,4],[0,0,3,0],[0,0,3],[2],[2,0],[3,0,3],[3,0],[0,0,4],[0,2,0],[2,0,4],[3],[0,2],[4],[0,3,0],[0,3],[4,0],[3,0,4],[0,2,0,4]] (by decide) (by decide) (by decide) (by decide)
def e4_8_4 : Ext 4 groups4 s4_8 :=
  mkExt [0,3,1,2] s4_19 [[],[4,0,3],[3,0,4],[0,0],[0],[0,4,0,3],[2,0],[0,3,0,0],[0,3],[2],[2,0,0],[0,3,0],[3,0,0],[0,4],[0,4,0],[3,0],[3],[0,0,2],[4],[3,0,3],[0,0,3],[0,2],[4,0],[0,0,3,0]] (by decide) (by decide) (by decide) (by decide)
def e4_8_5 : Ext 4 groups4 s4_8 :=
  mkExt [0,3,2,1] s4_27 [[],[0],[0,4],[2],[0,3],[3],[4],[0,2]] (by decide) (by decide) (by decide) (by decide)
def es4_8 : List (Ext 4 groups4 s4_8) := [e4_8_1,e4_8_2,e4_8_3,e4_8_4,e4_8_5]
theorem cover4_8 : List.Perm U4 (s4_8 ++ es4_8.flatMap (fun e => coset s4_8 e.g)) := by decide
def e4_9_1 : Ext 4 groups4 s4_9 :=
  mkExt [0,1,3,2] s4_19 [[],[0],[0,4,0,3],[2,0,4],[4,0,3],[3,0,2],[4,0,4],[0,4,0,4],[0,2],[0,2,0],[2],[2,0],[3,0],[3],[2,0,3],[4,0,2],[0,4,0],[0,4],[0,3,0],[0,3],[3,0,4],[0,4,0,2],[4,0],[4]] (by decide) (by decide) (by decide) (by decide)
def e4_9_2 : Ext 4 groups4 s4_9 :=
  mkExt [0,2,1,3] s4_23 [[],[0],[0,3],[2],[3],[0,2],[0,4],[4]] (by decide) (by decide) (by decide) (by decide)
def e4_9_3 : Ext 4 groups4 s4_9 :=
  mkExt [0,2,3,1] s4_19 [[],[3,0,4],[0,3,0,4],[0],[0,0],[4,0,3],[2,0],[0,3,0,2],[0,4,0],[2,0,0],[2],[0,4],[4,0,4],[3],[0,2],[0,0,4],[0,0,4,0],[3,0],[0,3],[3,0,2],[4,0],[0,3,0],[0,0,2],[4]] (by decide) (by decide) (by decide) (by decide)
def e4_9_4 : Ext 4 groups4 s4_9 :=
  mkExt [0,3,1,2] s4_19 [[],[4,0,2],[0,2,0,4],[0,0],[0],[2,0,4],[0,3],[0,0,4,0],[4,0,4],[2,0],[2],[0,0,4],[0,4,0],[3],[3,0],[0,4],[0,2,0,3],[3,0,0],[0,0,3],[4,0],[2,0,3],[0,2,0],[0,2],[4]] (by decide) (by decide) (by decide) (by decide)
def e4_9_5 : Ext 4 groups4 s4_9 :=
  mkExt [0,3,2,1] s4_19 [[],[2,0,3],[0,4,0,2],[4,0,2],[3,0,4],[0],[3,0,2],[0,4,0],[2,0],[0,4],[2],[4,0,3],[0,3],[3],[4,0,4],[3,0],[0,4,0,4],[0,3,0],[4,0],[2,0,4],[0,2],[0,4,0,3],[0,2,0],[4]] (by decide) (by decide) (by decide) (by decide)
def es4_9 : List (Ext 4 groups4 s4_9) := [e4_9_1,e4_9_2,e4_9_3,e4_9_4,e4_9_5]
theorem cover4_9 : List.Perm U4 (s4_9 ++ es4_9.flatMap (fun e => coset s4_9 e.g)) := by decide
def e4_10_1 : Ext 4 groups4 s4_10 :=
  mkExt [0,1,3,2] s4_19 [[],[0],[3,0,2],[3,0,2,0],[0,3,0,2],[0,3,0,2,0],[0,2,0,3,0,2],[2,0,3,0,2],[0,2,0],[0,2],[2,0],[2],[0,3,0],[0,3],[2,0,3],[2,0,3,0],[0,2,0,2],[3,0,3],[3,0],[3],[0,2,0,3],[0,2,0,3,0],[2,0,2],[0,3,0,3]] (by decide) (by decide) (by decide) (by decide)
def e4_10_2 : Ext 4 groups4 s4_10 :=
  mkExt [0,2,1,3] s4_19 [[],[2,0,3],[0],[0,2,0,3],[2,0,3,0],[0,2,0,3,0],[0,3,0,2,0],[0,2,0,2],[0,3,0,2],[2,0],[3,0,3],[2],[3,0,2,0],[2,0,2],[3,0,2],[0,2,0],[0,3,0,3],[0,2],[0,3],[3],[0,3,0],[0,2,0,3,0,2],[3,0],[2,0,3,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_10_3 : Ext 4 groups4 s4_10 :=
  mkExt [0,2,3,1] s4_25 [[],[0],[0,0],[0,3],[2,0],[2],[0,0,3],[0,2],[0,2,0],[3],[2,0,3],[3,0]] (by decide) (by decide) (by decide) (by decide)
def e4_10_4 : Ext 4 groups4 s4_10 :=
  mkExt [0,3,1,2] s4_25 [[],[0,0],[0],[2,0],[2,0,0],[2],[0,3],[0,0,2],[0,3,0],[3],[3,0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_10_5 : Ext 4 groups4 s4_10 :=
  mkExt [0,3,2,1] s4_26 [[],[0],[0,3],[2],[3],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_10_8 : Ext 4 groups4 s4_10 :=
  mkExt [1,2,0,3] s4_25 [[],[3,0],[0,0,2],[0,3,0],[0],[2],[0,0],[2,0,0],[0,2],[3],[0,3],[2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_10_10 : Ext 4 groups4 s4_10 :=
  mkExt [1,3,0,2] s4_19 [[],[3,0],[2,0,2],[2,0,0],[0,0,3],[0,0,2,0],[0,2,0,0],[0,2,0,2],[3,0,0],[3,0,2],[0],[2],[0,0,2],[0,0,0],[0,3],[0,2,0],[2,0,2,0],[2,0,3],[2,0],[3],[3,0,0,3],[0,0,2,0,2],[0,2],[0,0]] (by decide) (by decide) (by decide) (by decide)
def es4_10 : List (Ext 4 groups4 s4_10) := [e4_10_1,e4_10_2,e4_10_3,e4_10_4,e4_10_5,e4_10_8,e4_10_10]
theorem cover4_10 : List.Perm U4 (s4_10 ++ es4_10.flatMap (fun e => coset s4_10 e.g)) := by decide
def e4_11_1 : Ext 4 groups4 s4_11 :=
  mkExt [0,1,3,2] s4_20 [[],[0],[2],[2,0],[0,2],[0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_11_2 : Ext 4 groups4 s4_11 :=
  mkExt [0,2,1,3] s4_22 [[],[0],[0,2,0],[0,2],[2,0],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_11_3 : Ext 4 groups4 s4_11 :=
  mkExt [0,2,3,1] s4_19 [[],[2,0,2,0,0,2],[2,0,0,2,0,2],[0],[0,0],[0,2,0,0,2,0,2],[0,0,2,0],[0,2,0,2],[2,0,0,2,0],[0,0,2,0,0],[0,0,2],[2,0,0,2],[0,0,2,0,2],[2,0],[2],[0,2,0,0,2],[0,2,0,0,2,0],[2,0,0],[0,2,0],[2,0,2],[2,0,2,0,0],[0,2,0,0],[0,2],[2,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_11_4 : Ext 4 groups4 s4_11 :=
  mkExt [0,3,1,2] s4_19 [[],[2,0,0,2,0,2],[2,0,2,0,0,2],[0,0],[0],[0,2,0,0,2,0,2],[0,2,0,0],[2,0,2,0],[2,0,2,0,0],[0,2,0],[0,2],[2,0,2],[0,2,0,0,2],[2,0,0],[2],[0,0,2,0,2],[0,2,0,0,2,0],[2,0],[0,0,2,0,0],[2,0,0,2],[2,0,0,2,0],[0,0,2,0],[0,0,2],[0,2,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_11_5 : Ext 4 groups4 s4_11 :=
  mkExt [0,3,2,1] s4_28 [[],[0],[2],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_11_6 : Ext 4 groups4 s4_11 :=
  mkExt [1,0,2,3] s4_22 [[],[0,2,0],[0],[2,0],[0,2],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_11_7 : Ext 4 groups4 s4_11 :=
  mkExt [1,0,3,2] s4_27 [[],[0,2,0],[0],[2,0],[2],[0,2,0,2],[0,2],[2,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_11_9 : Ext 4 groups4 s4_11 :=
  mkExt [1,2,3,0] s4_27 [[],[0,0,2],[2,0],[0],[2],[0,0],[0,0,0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_11_11 : Ext 4 groups4 s4_11 :=
  mkExt [1,3,2,0] s4_19 [[],[0,0,2,0],[0,2,0,0],[2,0,0,2],[2,0,2],[0,2,0,0,2,0,2],[2,0,2,0,0,2],[0,2,0,2],[0,2,0,0,2],[0,0,2,0,0],[2,0],[0],[2,0,2,0,0],[0,0,2],[2],[2,0,0,2,0],[0,2,0,0,2,0],[0,2],[0,2,0],[0,0],[0,0,2,0,2],[2,0,0,2,0,2],[2,0,0],[2,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_11_13 : Ext 4 groups4 s4_11 :=
  mkExt [2,0,3,1] s4_19 [[],[0,0,2,0,2],[0,2,0,0,2],[2,0],[0,0,0,2],[0,0,2,0,0],[0,0,0,2,0],[2,0,0,2],[0,2,0,0],[0,0,2],[0,0,0],[0,2,0,2],[0,0,0,2,0,2],[0],[2],[0,0,0,2,0,0],[0,0,2,0,0,2],[0,2,0],[2,0,0],[0,2],[0,0,2,0],[2,0,0,2,0],[2,0,2],[0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_11_15 : Ext 4 groups4 s4_11 :=
  mkExt [2,1,3,0] s4_20 [[],[2,0],[2],[0],[0,0],[0,2]] (by decide) (by decide) (by decide) (by decide)
def es4_11 : List (Ext 4 groups4 s4_11) := [e4_11_1,e4_11_2,e4_11_3,e4_11_4,e4_11_5,e4_11_6,e4_11_7,e4_11_9,e4_11_11,e4_11_13,e4_11_15]
theorem cover4_11 : List.Perm U4 (s4_11 ++ es4_11.flatMap (fun e => coset s4_11 e.g)) := by decide
def e4_12_1 : Ext 4 groups4 s4_12 :=
  mkExt [0,1,3,2] s4_20 [[],[0],[0,3],[2],[3],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_12_2 : Ext 4 groups4 s4_12 :=
  mkExt [0,2,1,3] s4_19 [[],[0,2,0,3,0],[0],[2,0,3,0],[0,2,0,3],[2,0,3],[3,0,2],[0,3,0,3],[3,0,2,0],[0,2],[2,0,2],[0,2,0],[0,3,0,2],[3,0,3],[0,3,0,2,0],[2],[0,2,0,2],[2,0],[3,0],[0,3,0],[3],[0,2,0,3,0,2],[0,3],[2,0,3,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_12_3 : Ext 4 groups4 s4_12 :=
  mkExt [0,2,3,1] s4_25 [[],[0],[0,0],[0,3,0],[0,3],[0,0,2],[2,0,0],[2],[2,0],[3,0],[3],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_12_4 : Ext 4 groups4 s4_12 :=
  mkExt [0,3,1,2] s4_25 [[],[0,0],[0],[0,2,0],[0,0,3],[0,2],[2,0],[2],[0,3],[2,0,3],[3],[3,0]] (by decide) (by decide) (by decide) (by decide)
def e4_12_5 : Ext 4 groups4 s4_12 :=
  mkExt [0,3,2,1] s4_19 [[],[0,3,0,2,0],[3,0,2],[0,3,0,2],[3,0,2,0],[0],[2,0,3],[0,2,0,2],[0,3,0],[3,0,3],[0,3],[2,0,3,0],[0,2,0],[2,0],[0,2,0,3,0,2],[2],[2,0,3,0,2],[0,2],[2,0,2],[0,2,0,3],[3],[0,2,0,3,0],[3,0],[0,3,0,3]] (by decide) (by decide) (by decide) (by decide)
def e4_12_6 : Ext 4 groups4 s4_12 :=
  mkExt [1,0,2,3] s4_19 [[],[0,2,0,3,0,2],[2,0,3],[0,2,0],[0,3,0],[3,0,2],[0],[2,0,3,0,2],[0,2,0,3],[2,0],[3,0],[0,3,0,2],[2,0,3,0],[0,2],[0,2,0,3,0],[2],[0,3,0,3],[3,0,3],[0,3],[3,0,2,0],[3],[0,3,0,2,0],[2,0,2],[0,2,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_12_7 : Ext 4 groups4 s4_12 :=
  mkExt [1,0,3,2] s4_25 [[],[0,3,0],[0,2,0],[0],[2,0],[3,0],[0,3],[2],[3,0,2],[0,2],[3],[2,0,3]] (by decide) (by decide) (by decide) (by decide)
def es4_12 : List (Ext 4 groups4 s4_12) := [e4_12_1,e4_12_2,e4_12_3,e4_12_4,e4_12_5,e4_12_6,e4_12_7]
theorem cover4_12 : List.Perm U4 (s4_12 ++ es4_12.flatMap (fun e => coset s4_12 e.g)) := by decide
def e4_13_1 : Ext 4 groups4 s4_13 :=
  mkExt [0,1,3,2] s4_21 [[],[0],[2,0,2],[0,2,0,2],[2],[2,0],[0,2],[0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_13_2 : Ext 4 groups4 s4_13 :=
  mkExt [0,2,1,3] s4_23 [[],[0],[0,2,0],[0,2],[2,0],[2],[2,0,2],[0,2,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_13_3 : Ext 4 groups4 s4_13 :=
  mkExt [0,2,3,1] s4_25 [[],[0],[0,0],[0,0,2,0],[0,0,2],[2,0,2],[2,0],[2,0,0],[2],[0,2,0],[0,2],[0,2,0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_13_4 : Ext 4 groups4 s4_13 :=
  mkExt [0,3,1,2] s4_25 [[],[0,0],[0],[0,2,0,0],[0,2],[0,2,0],[2,0,0],[2,0],[2],[2,0,2],[0,0,2],[0,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_13_5 : Ext 4 groups4 s4_13 :=
  mkExt [0,3,2,1] s4_28 [[],[0],[0,2],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_13_6 : Ext 4 groups4 s4_13 :=
  mkExt [1,0,2,3] s4_21 [[],[2,0,2],[0],[0,2,0,2],[2],[0,2],[2,0],[0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_13_7 : Ext 4 groups4 s4_13 :=
  mkExt [1,0,3,2] s4_29 [[],[0],[2],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_13_9 : Ext 4 groups4 s4_13 :=
  mkExt [1,2,3,0] s4_8 [[],[0],[2],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_13_11 : Ext 4 groups4 s4_13 :=
  mkExt [1,3,2,0] s4_25 [[],[2,0,2],[0,2,0],[0,0,2,0],[2,0,0],[0],[0,2],[0,0,2],[2],[0,0],[2,0],[0,2,0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_13_13 : Ext 4 groups4 s4_13 :=
  mkExt [2,0,3,1] s4_23 [[],[2,0],[0,0,2],[0,0,0],[0],[2],[0,2],[0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_13_15 : Ext 4 groups4 s4_13 :=
  mkExt [2,1,3,0] s4_25 [[],[0,0,2],[2,0],[0,2,0,0],[2,0,2],[2,0,0],[0,2,0],[0],[2],[0,2],[0,0],[0,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def es4_13 : List (Ext 4 groups4 s4_13) := [e4_13_1,e4_13_2,e4_13_3,e4_13_4,e4_13_5,e4_13_6,e4_13_7,e4_13_9,e4_13_11,e4_13_13,e4_13_15]
theorem cover4_13 : List.Perm U4 (s4_13 ++ es4_13.flatMap (fun e => coset s4_13 e.g)) := by decide
def e4_14_1 : Ext 4 groups4 s4_14 :=
  mkExt [0,1,3,2] s4_21 [[],[0],[0,2],[2],[0,4],[3],[4],[0,3]] (by decide) (by decide) (by decide) (by decide)
def e4_14_2 : Ext 4 groups4 s4_14 :=
  mkExt [0,2,1,3] s4_19 [[],[0,2,0,3],[0],[2,0,3],[4,0,2],[3,0,4],[0,2,0,4],[2],[3,0,2],[0,3,0],[2,0],[0,3],[2,0,4],[0,2],[4,0,3],[3,0],[0,2,0],[3],[0,4,0],[4,0],[0,4],[2,0,2],[4],[0,2,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_14_3 : Ext 4 groups4 s4_14 :=
  mkExt [0,2,3,1] s4_19 [[],[0,4,0,2],[2,0,4],[0],[0,0],[4,0,2],[0,4,0],[2],[2,0,0],[0,0,3],[0,4],[2,0],[0,2],[2,0,3],[3,0],[0,2,0],[0,2,0,0],[3],[4,0],[0,0,2],[2,0,2],[0,3],[4],[0,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_14_4 : Ext 4 groups4 s4_14 :=
  mkExt [0,3,1,2] s4_19 [[],[0,3,0,2],[3,0,2],[0,0],[0],[2,0,3],[0,3,0],[2],[2,0],[0,3],[0,0,4],[2,0,0],[0,0,2],[3,0],[0,4],[2,0,2],[0,0,2,0],[3],[2,0,4],[0,2],[0,2,0],[4,0],[4],[0,2,0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_14_5 : Ext 4 groups4 s4_14 :=
  mkExt [0,3,2,1] s4_19 [[],[0,2,0,4],[4,0,3],[3,0,2],[2,0,4],[0],[0,2,0,3],[2],[0,4],[2,0],[0,4,0],[4,0,2],[3,0],[0,3,0],[2,0,2],[0,3],[0,2,0,2],[3],[0,2],[2,0,3],[4,0],[3,0,4],[4],[0,2,0]] (by decide) (by decide) (by decide) (by decide)
def es4_14 : List (Ext 4 groups4 s4_14) := [e4_14_1,e4_14_2,e4_14_3,e4_14_4,e4_14_5]
theorem cover4_14 : List.Perm U4 (s4_14 ++ es4_14.flatMap (fun e => coset s4_14 e.g)) := by decide
def e4_15_1 : Ext 4 groups4 s4_15 :=
  mkExt [0,1,3,2] s4_20 [[],[0],[0,2,0],[0,2],[2,0],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_15_2 : Ext 4 groups4 s4_15 :=
  mkExt [0,2,1,3] s4_24 [[],[0],[2],[0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_15_3 : Ext 4 groups4 s4_15 :=
  mkExt [0,2,3,1] s4_19 [[],[2,0,0,2,0,2],[0,2,0,0,2,0,2],[0],[0,0],[2,0,2,0,0,2],[0,2,0,0],[2,0,2,0],[2,0,2],[0,2],[0,2,0],[2,0,2,0,0],[2,0,0,2],[0,0,2,0,0],[0,0,2,0],[2,0,0,2,0],[0,2,0,2],[0,0,2],[2,0,0],[0,2,0,0,2],[0,0,2,0,2],[2],[2,0],[0,2,0,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_15_4 : Ext 4 groups4 s4_15 :=
  mkExt [0,3,1,2] s4_19 [[],[2,0,2,0,0,2],[0,2,0,0,2,0,2],[0,0],[0],[2,0,0,2,0,2],[0,0,2,0],[0,2,0,2],[2,0,0,2],[0,0,2],[0,0,2,0,0],[2,0,0,2,0],[2,0,2],[0,2,0],[0,2,0,0],[2,0,2,0,0],[2,0,2,0],[0,2],[2,0],[0,0,2,0,2],[0,2,0,0,2],[2],[2,0,0],[0,2,0,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_15_5 : Ext 4 groups4 s4_15 :=
  mkExt [0,3,2,1] s4_26 [[],[0],[0,2,0],[0,2],[2,0],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_15_6 : Ext 4 groups4 s4_15 :=
  mkExt [1,0,2,3] s4_26 [[],[0,2,0],[0],[2,0],[0,2],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_15_7 : Ext 4 groups4 s4_15 :=
  mkExt [1,0,3,2] s4_23 [[],[0,2,0],[0],[2,0],[0,2],[2,0,2],[2],[0,2,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_15_8 : Ext 4 groups4 s4_15 :=
  mkExt [1,2,0,3] s4_19 [[],[0,0,2,0],[0,2,0,0,2,0,2],[2,0,2],[2,0,0,2],[0,2,0,0],[2,0,2,0,0,2],[0,2,0,2],[0],[2,0],[0,0,2,0,0],[0,2,0,0,2],[0,0],[0,2,0],[2,0,0,2,0,2],[0,0,2,0,2],[2,0,2,0],[2,0,0],[0,0,2],[2,0,2,0,0],[2,0,0,2,0],[2],[0,2],[0,2,0,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_15_10 : Ext 4 groups4 s4_15 :=
  mkExt [1,3,0,2] s4_23 [[],[0,0,2],[2,0],[0],[0,0,0],[0,2],[2],[0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_15_12 : Ext 4 groups4 s4_15 :=
  mkExt [2,0,1,3] s4_19 [[],[0,2,0,0],[0,2,0,0,2,0,2],[2,0,0,2],[2,0,2],[0,0,2,0],[2,0,0,2,0,2],[2,0,2,0],[0,0],[2,0,0],[0,2,0],[0,0,2,0,2],[0],[0,0,2,0,0],[2,0,2,0,0,2],[0,2,0,0,2],[0,2,0,2],[2,0],[0,2],[2,0,0,2,0],[2,0,2,0,0],[2],[0,0,2],[0,2,0,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e4_15_14 : Ext 4 groups4 s4_15 :=
  mkExt [2,1,0,3] s4_20 [[],[0,2,0],[0],[2,0],[0,2],[2]] (by decide) (by decide) (by decide) (by decide)
def es4_15 : List (Ext 4 groups4 s4_15) := [e4_15_1,e4_15_2,e4_15_3,e4_15_4,e4_15_5,e4_15_6,e4_15_7,e4_15_8,e4_15_10,e4_15_12,e4_15_14]
theorem cover4_15 : List.Perm U4 (s4_15 ++ es4_15.flatMap (fun e => coset s4_15 e.g)) := by decide
def e4_16_1 : Ext 4 groups4 s4_16 :=
  mkExt [0,1,3,2] s4_21 [[],[0],[2,0,2],[0,2,0,2],[0,2,0],[0,2],[2,0],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_16_2 : Ext 4 groups4 s4_16 :=
  mkExt [0,2,1,3] s4_24 [[],[0],[0,2],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_16_3 : Ext 4 groups4 s4_16 :=
  mkExt [0,2,3,1] s4_25 [[],[0],[0,0],[0,2,0,0],[0,2,0],[0,2],[2,0,2],[0,0,2],[0,0,2,0],[2,0,0],[2,0],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_16_4 : Ext 4 groups4 s4_16 :=
  mkExt [0,3,1,2] s4_25 [[],[0,0],[0],[0,0,2,0],[2,0,2],[0,0,2],[0,2,0],[0,2],[0,2,0,0],[2,0],[2,0,0],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_16_5 : Ext 4 groups4 s4_16 :=
  mkExt [0,3,2,1] s4_27 [[],[0],[0,2,0],[0,2],[2,0,2],[0,2,0,2],[2,0],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_16_6 : Ext 4 groups4 s4_16 :=
  mkExt [1,0,2,3] s4_21 [[],[2,0,2],[0],[0,2,0,2],[0,2,0],[2,0],[0,2],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_16_7 : Ext 4 groups4 s4_16 :=
  mkExt [1,0,3,2] s4_29 [[],[0],[0,2],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_16_8 : Ext 4 groups4 s4_16 :=
  mkExt [1,2,0,3] s4_25 [[],[0,2,0],[2,0,2],[0,0,2,0],[0],[2,0,0],[0,0],[2,0],[0,2,0,0],[0,2],[0,0,2],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_16_10 : Ext 4 groups4 s4_16 :=
  mkExt [1,3,0,2] s4_9 [[],[0],[0,2],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_16_12 : Ext 4 groups4 s4_16 :=
  mkExt [2,0,1,3] s4_25 [[],[2,0,2],[0,2,0],[0,2,0,0],[0,0],[2,0],[0],[2,0,0],[0,0,2,0],[0,0,2],[0,2],[2]] (by decide) (by decide) (by decide) (by decide)
def e4_16_14 : Ext 4 groups4 s4_16 :=
  mkExt [2,1,0,3] s4_27 [[],[2,0,2],[0,2,0],[2,0],[0],[0,2,0,2],[0,2],[2]] (by decide) (by decide) (by decide) (by decide)
def es4_16 : List (Ext 4 groups4 s4_16) := [e4_16_1,e4_16_2,e4_16_3,e4_16_4,e4_16_5,e4_16_6,e4_16_7,e4_16_8,e4_16_10,e4_16_12,e4_16_14]
theorem cover4_16 : List.Perm U4 (s4_16 ++ es4_16.flatMap (fun e => coset s4_16 e.g)) := by decide
def e4_17_6 : Ext 4 groups4 s4_17 :=
  mkExt [1,0,2,3] s4_19 [[],[2],[3],[4],[5],[6],[0],[0,2],[0,3],[0,4],[0,5],[0,6],[3,0],[4,0],[0,3,0],[0,4,0],[3,0,5],[3,0,6],[5,0],[6,0],[0,5,0],[0,6,0],[5,0,5],[5,0,6]] (by decide) (by decide) (by decide) (by decide)
def e4_17_12 : Ext 4 groups4 s4_17 :=
  mkExt [2,0,1,3] s4_19 [[],[2],[3],[4],[5],[6],[3,0],[5,0],[0,0],[0,0,2],[0,0,6],[0,0,5],[0],[0,2],[0,3],[0,4],[0,5],[0,6],[2,0],[4,0],[2,0,3],[2,0,4],[0,2,0],[0,4,0]] (by decide) (by decide) (by decide) (by decide)
def e4_17_18 : Ext 4 groups4 s4_17 :=
  mkExt [3,0,1,2] s4_19 [[],[2],[3],[4],[5],[6],[4,0],[6,0],[4,0,3],[0,0,0],[0,2,0],[0,5,0],[2,0],[5,0],[0,0,6],[0,0,5],[0,0],[0,0,2],[0],[0,2],[0,3],[0,4],[0,5],[0,6]] (by decide) (by decide) (by decide) (by decide)
def es4_17 : List (Ext 4 groups4 s4_17) := [e4_17_6,e4_17_12,e4_17_18]
theorem cover4_17 : List.Perm U4 (s4_17 ++ es4_17.flatMap (fun e => coset s4_17 e.g)) := by decide
def e4_18_2 : Ext 4 groups4 s4_18 :=
  mkExt [0,2,1,3] s4_19 [[],[2],[0],[0,2],[2,0],[0,2,0],[3],[4],[3,0],[3,0,2],[4,0],[4,0,2],[0,3],[0,4],[0,3,0],[3,0,4],[0,4,0],[0,4,0,2],[2,0,3],[2,0,4],[4,0,3],[4,0,4],[0,4,0,3],[0,4,0,4]] (by decide) (by decide) (by decide) (by decide)
def e4_18_4 : Ext 4 groups4 s4_18 :=
  mkExt [0,3,1,2] s4_19 [[],[2],[2,0],[0,0],[0],[0,2],[3],[4],[4,0],[3,0,0],[3,0],[3,0,2],[0,0,4],[0,0,3],[4,0,3],[4,0,4],[0,0,4,0],[0,3,0,4],[0,3],[0,4],[0,4,0],[3,0,4],[0,3,0],[0,3,0,2]] (by decide) (by decide) (by decide) (by decide)
def e4_18_8 : Ext 4 groups4 s4_18 :=
  mkExt [1,2,0,3] s4_19 [[],[2],[3,0],[0,0,4],[4,0],[4,0,2],[3],[4],[0],[0,2],[2,0],[0,4,0],[0,0],[0,0,2],[0,3],[0,4],[0,0,4,0],[0,2,0],[2,0,0],[4,0,4],[2,0,3],[2,0,4],[0,2,0,4],[0,2,0,3]] (by decide) (by decide) (by decide) (by decide)
def e4_18_10 : Ext 4 groups4 s4_18 :=
  mkExt [1,3,0,2] s4_19 [[],[2],[4,0],[4,0,2],[3,0],[3,0,2],[3],[4],[2,0],[0,3,0],[0],[0,2],[4,0,3],[0,0,0],[2,0,3],[2,0,4],[0,0,4],[0,0,3],[0,2,0],[3,0,4],[0,3],[0,4],[0,0,2],[0,0]] (by decide) (by decide) (by decide) (by decide)
def e4_18_16 : Ext 4 groups4 s4_18 :=
  mkExt [2,3,0,1] s4_21 [[],[2],[3],[4],[0],[0,2],[0,3],[0,4]] (by decide) (by decide) (by decide) (by decide)
def es4_18 : List (Ext 4 groups4 s4_18) := [e4_18_2,e4_18_4,e4_18_8,e4_18_10,e4_18_16]
theorem cover4_18 : List.Perm U4 (s4_18 ++ es4_18.flatMap (fun e => coset s4_18 e.g)) := by decide
def es4_19 : List (Ext 4 groups4 s4_19) := []
theorem cover4_19 : List.Perm U4 (s4_19 ++ es4_19.flatMap (fun e => coset s4_19 e.g)) := by decide
def e4_20_2 : Ext 4 groups4 s4_20 :=
  mkExt [0,2,1,3] s4_19 [[],[2],[0],[0,2],[2,0],[0,2,0],[0,3,0],[3,0,4],[0,3],[0,4],[2,0,3],[0,4,0],[3,0],[3,0,2],[3],[4],[2,0,5],[4,0],[5,0],[0,5,0],[5],[6],[0,5],[0,6]] (by decide) (by decide) (by decide) (by decide)
def e4_20_4 : Ext 4 groups4 s4_20 :=
  mkExt [0,3,1,2] s4_19 [[],[2],[2,0],[0,0],[0],[0,2],[4,0,3],[0,4,0],[0,0,5],[0,0,6],[0,3],[0,4],[4,0],[0,6,0],[3],[4],[0,5],[0,6],[6,0],[4,0,5],[5],[6],[0,0,3],[5,0]] (by decide) (by decide) (by decide) (by decide)
def e4_20_6 : Ext 4 groups4 s4_20 :=
  mkExt [1,0,2,3] s4_19 [[],[2],[0,3,0],[0,4,0],[0,5,0],[0,6,0],[0],[0,2],[3,0],[4,0],[5,0],[6,0],[0,3],[0,4],[3],[4],[5,0,6],[5,0,5],[0,5],[0,6],[5],[6],[3,0,6],[3,0,5]] (by decide) (by decide) (by decide) (by decide)
def es4_20 : List (Ext 4 groups4 s4_20) := [e4_20_2,e4_20_4,e4_20_6]
theorem cover4_20 : List.Perm U4 (s4_20 ++ es4_20.flatMap (fun e => coset s4_20 e.g)) := by decide
def e4_21_2 : Ext 4 groups4 s4_21 :=
  mkExt [0,2,1,3] s4_19 [[],[2],[0],[0,2],[2,0],[0,2,0],[3],[4],[3,0],[0,6,0],[0,5],[0,6],[0,3],[0,4],[0,3,0],[6,0],[5],[6],[0,7,0],[7,0],[0,7],[0,8],[7],[8]] (by decide) (by decide) (by decide) (by decide)
def e4_21_4 : Ext 4 groups4 s4_21 :=
  mkExt [0,3,1,2] s4_19 [[],[2],[2,0],[0,0],[0],[0,2],[3],[4],[0,5],[0,6],[3,0],[0,0,8],[0,0,4],[6,0],[0,7],[0,8],[5],[6],[0,3],[0,4],[0,0,5],[7,0],[7],[8]] (by decide) (by decide) (by decide) (by decide)
def es4_21 : List (Ext 4 groups4 s4_21) := [e4_21_2,e4_21_4]
theorem cover4_21 : List.Perm U4 (s4_21 ++ es4_21.flatMap (fun e => coset s4_21 e.g)) := by decide
def e4_22_1 : Ext 4 groups4 s4_22 :=
  mkExt [0,1,3,2] s4_19 [[],[0],[2],[2,0],[0,2],[0,2,0],[3],[0,3],[4],[4,0],[0,4],[0,4,0],[5],[5,0],[6],[6,0],[2,0,4],[4,0,4],[0,5],[0,5,0],[0,6],[0,6,0],[2,0,6],[4,0,6]] (by decide) (by decide) (by decide) (by decide)
def e4_22_3 : Ext 4 groups4 s4_22 :=
  mkExt [0,2,3,1] s4_19 [[],[2,0],[2],[0],[0,0],[0,2],[3],[4,0],[4],[3,0],[0,0,6],[3,0,2],[5],[0,3],[6],[5,0],[0,4],[0,3,0],[0,0,3],[0,5],[0,0,4],[3,0,5],[0,6],[0,5,0]] (by decide) (by decide) (by decide) (by decide)
def e4_22_9 : Ext 4 groups4 s4_22 :=
  mkExt [1,2,3,0] s4_19 [[],[5,0],[2],[3,0],[4,0,0],[0,0,6],[3],[6,0],[4],[0],[0,3,0],[0,2],[5],[4,0],[6],[0,3],[0,0],[0,4],[0,0,0],[0,0,4],[0,4,0],[0,5],[0,0,3],[0,6]] (by decide) (by decide) (by decide) (by decide)
def es4_22 : List (Ext 4 groups4 s4_22) := [e4_22_1,e4_22_3,e4_22_9]
theorem cover4_22 : List.Perm U4 (s4_22 ++ es4_22.flatMap (fun e => coset s4_22 e.g)) := by decide
def e4_23_1 : Ext 4 groups4 s4_23 :=
  mkExt [0,1,3,2] s4_19 [[],[0],[2],[2,0],[0,2],[0,2,0],[0,3],[3],[0,4],[0,4,0],[4],[4,0],[5,0],[5],[0,7,0],[0,7],[6],[0,8],[0,5,0],[0,5],[7,0],[7],[0,6],[8]] (by decide) (by decide) (by decide) (by decide)
def e4_23_3 : Ext 4 groups4 s4_23 :=
  mkExt [0,2,3,1] s4_19 [[],[2,0],[2],[0],[0,0],[0,2],[4,0],[3],[0,0,6],[0,7],[4],[0,8],[0,3],[5],[0,4],[0,0,8],[6],[5,0],[0,5],[0,0,3],[0,6],[7],[7,0],[8]] (by decide) (by decide) (by decide) (by decide)
def es4_23 : List (Ext 4 groups4 s4_23) := [e4_23_1,e4_23_3]
theorem cover4_23 : List.Perm U4 (s4_23 ++ es4_23.flatMap (fun e => coset s4_23 e.g)) := by decide
def e4_24_1 : Ext 4 groups4 s4_24 :=
  mkExt [0,1,3,2] s4_19 [[],[0],[2],[2,0],[0,2],[0,2,0],[4,0,4],[0,4,0,4],[4,0,3],[2,0,3],[0,4,0,3],[2,0,4],[3,0,4],[0,4,0,2],[0,3,0],[0,3],[0,4,0],[0,4],[3,0,2],[4,0,2],[3,0],[3],[4,0],[4]] (by decide) (by decide) (by decide) (by decide)
def e4_24_3 : Ext 4 groups4 s4_24 :=
  mkExt [0,2,3,1] s4_19 [[],[2,0],[2],[0],[0,0],[0,2],[3,0,4],[0,3,0,2],[0,4,0],[0,3],[0,3,0],[0,4],[4,0,4],[0,3,0,4],[4,0,3],[0,0,4],[0,0,4,0],[0,0,3],[3,0,0],[3,0,2],[4,0],[3],[3,0],[4]] (by decide) (by decide) (by decide) (by decide)
def e4_24_6 : Ext 4 groups4 s4_24 :=
  mkExt [1,0,2,3] s4_19 [[],[4,0,4],[2],[3,0,4],[4,0,3],[0,3,0],[0],[0,4,0,4],[0,2],[3,0,2],[0,4,0,3],[3,0],[2,0],[0,4,0,2],[0,2,0],[4,0,2],[0,4,0],[4,0],[2,0,3],[0,3],[2,0,4],[3],[0,4],[4]] (by decide) (by decide) (by decide) (by decide)
def e4_24_7 : Ext 4 groups4 s4_24 :=
  mkExt [1,0,3,2] s4_23 [[],[2],[0],[0,2],[0,3],[0,4],[3],[4]] (by decide) (by decide) (by decide) (by decide)
def e4_24_12 : Ext 4 groups4 s4_24 :=
  mkExt [2,0,1,3] s4_19 [[],[3,0,4],[2],[4,0,4],[0,4,0],[4,0,3],[2,0],[0,3,0,2],[0,0],[3,0,0],[0,3,0],[4,0],[0],[0,3,0,4],[0,2],[3,0,2],[0,0,4,0],[3,0],[0,3],[0,0,4],[0,4],[3],[0,0,3],[4]] (by decide) (by decide) (by decide) (by decide)
def es4_24 : List (Ext 4 groups4 s4_24) := [e4_24_1,e4_24_3,e4_24_6,e4_24_7,e4_24_12]
theorem cover4_24 : List.Perm U4 (s4_24 ++ es4_24.flatMap (fun e => coset s4_24 e.g)) := by decide
def e4_25_1 : Ext 4 groups4 s4_25 :=
  mkExt [0,1,3,2] s4_19 [[],[0],[0,3],[2],[3],[0,2],[0,4],[4],[5],[0,6],[0,5],[6],[7],[0,10],[0,11],[8],[9],[0,12],[0,7],[10],[11],[0,8],[0,9],[12]] (by decide) (by decide) (by decide) (by decide)
def es4_25 : List (Ext 4 groups4 s4_25) := [e4_25_1]
theorem cover4_25 : List.Perm U4 (s4_25 ++ es4_25.flatMap (fun e => coset s4_25 e.g)) := by decide
def e4_26_1 : Ext 4 groups4 s4_26 :=
  mkExt [0,1,3,2] s4_19 [[],[0],[0,2,0],[0,2],[2,0],[2],[3],[0,3],[0,4,0],[0,4],[4,0],[4],[0,5,0],[0,5],[0,6,0],[0,6],[4,0,6],[2,0,6],[5,0],[5],[6,0],[6],[4,0,4],[2,0,4]] (by decide) (by decide) (by decide) (by decide)
def e4_26_2 : Ext 4 groups4 s4_26 :=
  mkExt [0,2,1,3] s4_19 [[],[0,2,0],[0],[2,0],[0,2],[2],[3],[2,0,5],[3,0],[4,0],[3,0,2],[4],[0,3],[2,0,3],[0,3,0],[0,4,0],[3,0,4],[0,4],[0,5],[5],[0,5,0],[6],[5,0],[0,6]] (by decide) (by decide) (by decide) (by decide)
def e4_26_8 : Ext 4 groups4 s4_26 :=
  mkExt [1,2,0,3] s4_19 [[],[5,0,2],[3,0],[5,0],[0,0,4],[2],[3],[0,5,0],[0],[6,0],[0,2],[4],[0,0],[0,6,0],[0,3],[4,0,0],[0,4],[0,0,2],[0,0,6],[5],[0,5],[6],[0,6],[4,0]] (by decide) (by decide) (by decide) (by decide)
def es4_26 : List (Ext 4 groups4 s4_26) := [e4_26_1,e4_26_2,e4_26_8]
theorem cover4_26 : List.Perm U4 (s4_26 ++ es4_26.flatMap (fun e => coset s4_26 e.g)) := by decide
def e4_27_1 : Ext 4 groups4 s4_27 :=
  mkExt [0,1,3,2] s4_19 [[],[0],[0,2,0],[0,2],[2,0],[2],[0,3],[3],[4,0],[4],[0,4,0],[0,4],[0,7],[0,7,0],[5],[5,0],[6],[0,8],[7],[7,0],[0,5],[0,5,0],[0,6],[8]] (by decide) (by decide) (by decide) (by decide)
def e4_27_2 : Ext 4 groups4 s4_27 :=
  mkExt [0,2,1,3] s4_19 [[],[0,2,0],[0],[2,0],[0,2],[2],[0,5,0],[3],[0,5],[4],[0,6],[4,0],[5,0],[0,3],[5],[0,4],[6],[0,4,0],[7],[0,7],[7,0],[0,8],[0,7,0],[8]] (by decide) (by decide) (by decide) (by decide)
def es4_27 : List (Ext 4 groups4 s4_27) := [e4_27_1,e4_27_2]
theorem cover4_27 : List.Perm U4 (s4_27 ++ es4_27.flatMap (fun e => coset s4_27 e.g)) := by decide
def e4_28_1 : Ext 4 groups4 s4_28 :=
  mkExt [0,1,3,2] s4_19 [[],[0],[0,2,0],[0,2],[2,0],[2],[4,0,4],[0,4,0,4],[2,0,4],[0,4,0,3],[2,0,3],[4,0,3],[4,0,2],[3,0,2],[3],[3,0],[4],[4,0],[0,4,0,2],[3,0,4],[0,3],[0,3,0],[0,4],[0,4,0]] (by decide) (by decide) (by decide) (by decide)
def e4_28_2 : Ext 4 groups4 s4_28 :=
  mkExt [0,2,1,3] s4_19 [[],[0,2,0],[0],[2,0],[0,2],[2],[0,3,0],[0,4,0],[0,3],[0,4,0,2],[0,4],[3,0,4],[3,0],[4,0],[3],[4,0,2],[4],[3,0,2],[0,4,0,3],[4,0,3],[2,0,4],[4,0,4],[2,0,3],[0,4,0,4]] (by decide) (by decide) (by decide) (by decide)
def e4_28_6 : Ext 4 groups4 s4_28 :=
  mkExt [1,0,2,3] s4_19 [[],[4,0,4],[0,3,0],[4,0,3],[3,0,4],[2],[0],[0,4,0,4],[3,0],[0,4,0,3],[3,0,2],[0,2],[0,3],[2,0,3],[3],[2,0,4],[4],[0,4],[0,4,0,2],[2,0],[4,0,2],[0,2,0],[4,0],[0,4,0]] (by decide) (by decide) (by decide) (by decide)
def e4_28_7 : Ext 4 groups4 s4_28 :=
  mkExt [1,0,3,2] s4_27 [[],[2],[0],[0,2],[3],[4],[0,3],[0,4]] (by decide) (by decide) (by decide) (by decide)
def e4_28_13 : Ext 4 groups4 s4_28 :=
  mkExt [2,0,3,1] s4_19 [[],[3,0,2],[4,0],[3,0],[4,0,2],[2],[2,0,3],[0,0,4],[4,0,3],[0,0,3],[0,0,0],[2,0,4],[2,0],[0],[3],[0,2],[4],[0,3,0],[0,0,2],[0,3],[3,0,4],[0,4],[0,2,0],[0,0]] (by decide) (by decide) (by decide) (by decide)
def es4_28 : List (Ext 4 groups4 s4_28) := [e4_28_1,e4_28_2,e4_28_6,e4_28_7,e4_28_13]
theorem cover4_28 : List.Perm U4 (s4_28 ++ es4_28.flatMap (fun e => coset s4_28 e.g)) := by decide
def e4_29_1 : Ext 4 groups4 s4_29 :=
  mkExt [0,1,3,2] s4_21 [[],[0],[0,2],[2],[3],[0,4],[0,3],[4]] (by decide) (by decide) (by decide) (by decide)
def e4_29_2 : Ext 4 groups4 s4_29 :=
  mkExt [0,2,1,3] s4_23 [[],[0],[2],[0,3],[0,2],[3],[0,4],[4]] (by decide) (by decide) (by decide) (by decide)
def e4_29_3 : Ext 4 groups4 s4_29 :=
  mkExt [0,2,3,1] s4_25 [[],[0],[0,0],[2],[0,0,3],[0,4],[0,2],[0,0,4],[3],[0,0,2],[0,3],[4]] (by decide) (by decide) (by decide) (by decide)
def e4_29_4 : Ext 4 groups4 s4_29 :=
  mkExt [0,3,1,2] s4_25 [[],[0,0],[0],[2],[0,3],[0,0,4],[0,0,2],[0,4],[3],[0,2],[0,0,3],[4]] (by decide) (by decide) (by decide) (by decide)
def e4_29_5 : Ext 4 groups4 s4_29 :=
  mkExt [0,3,2,1] s4_27 [[],[0],[2],[0,4],[0,3],[3],[0,2],[4]] (by decide) (by decide) (by decide) (by decide)
def es4_29 : List (Ext 4 groups4 s4_29) := [e4_29_1,e4_29_2,e4_29_3,e4_29_4,e4_29_5]
theorem cover4_29 : List.Perm U4 (s4_29 ++ es4_29.flatMap (fun e => coset s4_29 e.g)) := by decide
theorem step4 (H : Subgroup (Equiv.Perm (Fin 4))) :
  ∀ S ∈ groups4, Includes H S → ∀ p ∈ H, code p ∉ S →
    ∃ T ∈ groups4, S.length < T.length ∧ Includes H T := by
  intro S hs hS p hp hn
  simp only [groups4, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact extend es4_0 cover4_0 fullU4 H hS p hp hn
  · exact extend es4_1 cover4_1 fullU4 H hS p hp hn
  · exact extend es4_2 cover4_2 fullU4 H hS p hp hn
  · exact extend es4_3 cover4_3 fullU4 H hS p hp hn
  · exact extend es4_4 cover4_4 fullU4 H hS p hp hn
  · exact extend es4_5 cover4_5 fullU4 H hS p hp hn
  · exact extend es4_6 cover4_6 fullU4 H hS p hp hn
  · exact extend es4_7 cover4_7 fullU4 H hS p hp hn
  · exact extend es4_8 cover4_8 fullU4 H hS p hp hn
  · exact extend es4_9 cover4_9 fullU4 H hS p hp hn
  · exact extend es4_10 cover4_10 fullU4 H hS p hp hn
  · exact extend es4_11 cover4_11 fullU4 H hS p hp hn
  · exact extend es4_12 cover4_12 fullU4 H hS p hp hn
  · exact extend es4_13 cover4_13 fullU4 H hS p hp hn
  · exact extend es4_14 cover4_14 fullU4 H hS p hp hn
  · exact extend es4_15 cover4_15 fullU4 H hS p hp hn
  · exact extend es4_16 cover4_16 fullU4 H hS p hp hn
  · exact extend es4_17 cover4_17 fullU4 H hS p hp hn
  · exact extend es4_18 cover4_18 fullU4 H hS p hp hn
  · exact extend es4_19 cover4_19 fullU4 H hS p hp hn
  · exact extend es4_20 cover4_20 fullU4 H hS p hp hn
  · exact extend es4_21 cover4_21 fullU4 H hS p hp hn
  · exact extend es4_22 cover4_22 fullU4 H hS p hp hn
  · exact extend es4_23 cover4_23 fullU4 H hS p hp hn
  · exact extend es4_24 cover4_24 fullU4 H hS p hp hn
  · exact extend es4_25 cover4_25 fullU4 H hS p hp hn
  · exact extend es4_26 cover4_26 fullU4 H hS p hp hn
  · exact extend es4_27 cover4_27 fullU4 H hS p hp hn
  · exact extend es4_28 cover4_28 fullU4 H hS p hp hn
  · exact extend es4_29 cover4_29 fullU4 H hS p hp hn
theorem valid4_8 : ∀ c ∈ s4_8, valid 4 c := by decide
theorem valid4_9 : ∀ c ∈ s4_9, valid 4 c := by decide
theorem valid4_14 : ∀ c ∈ s4_14, valid 4 c := by decide
theorem valid4_19 : ∀ c ∈ s4_19, valid 4 c := by decide
theorem valid4_21 : ∀ c ∈ s4_21, valid 4 c := by decide
theorem valid4_23 : ∀ c ∈ s4_23, valid 4 c := by decide
theorem valid4_25 : ∀ c ∈ s4_25, valid 4 c := by decide
theorem valid4_27 : ∀ c ∈ s4_27, valid 4 c := by decide
theorem valid4_29 : ∀ c ∈ s4_29, valid 4 c := by decide
def gen4_8 : List Code := [[1,2,3,0]]
def k4_8 : Subgroup (Equiv.Perm (Fin 4)) := subgroup 4 gen4_8
theorem match4_8 : Matches k4_8 s4_8 :=
  subgroup_matches gen4_8 s4_8 [[],[0],[0,0],[0,0,0]] (by decide) (by decide) (by decide) (by decide)
def t4_8 : T 4 := ⟨k4_8,(trans_iff (by decide) match4_8 valid4_8).mpr (by decide)⟩
theorem card4_8 : Nat.card k4_8 = 4 := matches_card match4_8 valid4_8 (by decide)
def gen4_29 : List Code := [[1,0,3,2],[2,3,0,1]]
def k4_29 : Subgroup (Equiv.Perm (Fin 4)) := subgroup 4 gen4_29
theorem match4_29 : Matches k4_29 s4_29 :=
  subgroup_matches gen4_29 s4_29 [[],[0],[1],[0,1]] (by decide) (by decide) (by decide) (by decide)
def t4_29 : T 4 := ⟨k4_29,(trans_iff (by decide) match4_29 valid4_29).mpr (by decide)⟩
theorem card4_29 : Nat.card k4_29 = 4 := matches_card match4_29 valid4_29 (by decide)
def gen4_21 : List Code := [[0,1,3,2],[1,0,2,3],[2,3,0,1]]
def k4_21 : Subgroup (Equiv.Perm (Fin 4)) := subgroup 4 gen4_21
theorem match4_21 : Matches k4_21 s4_21 :=
  subgroup_matches gen4_21 s4_21 [[],[0],[1],[0,1],[2],[1,2],[0,2],[0,1,2]] (by decide) (by decide) (by decide) (by decide)
def t4_21 : T 4 := ⟨k4_21,(trans_iff (by decide) match4_21 valid4_21).mpr (by decide)⟩
theorem card4_21 : Nat.card k4_21 = 8 := matches_card match4_21 valid4_21 (by decide)
def gen4_25 : List Code := [[0,2,3,1],[1,0,3,2]]
def k4_25 : Subgroup (Equiv.Perm (Fin 4)) := subgroup 4 gen4_25
theorem match4_25 : Matches k4_25 s4_25 :=
  subgroup_matches gen4_25 s4_25 [[],[0],[0,0],[1],[1,0,0],[1,0],[0,1],[0,1,0],[0,1,0,0],[0,0,1],[1,0,1],[0,0,1,0]] (by decide) (by decide) (by decide) (by decide)
def t4_25 : T 4 := ⟨k4_25,(trans_iff (by decide) match4_25 valid4_25).mpr (by decide)⟩
theorem card4_25 : Nat.card k4_25 = 12 := matches_card match4_25 valid4_25 (by decide)
def k4_19 : Subgroup (Equiv.Perm (Fin 4)) := ⊤
theorem match4_19 : Matches k4_19 s4_19 := by
  intro p
  exact ⟨fun _ => fullU4 p,fun _ => trivial⟩
def t4_19 : T 4 := ⟨k4_19,(trans_iff (by decide) match4_19 valid4_19).mpr (by decide)⟩
theorem card4_19 : Nat.card k4_19 = 24 := matches_card match4_19 valid4_19 (by decide)
def reps4 : Fin 5 → T 4 := ![t4_8,t4_29,t4_21,t4_25,t4_19]
def trans4 : List (List Code) := [s4_8,s4_9,s4_14,s4_19,s4_21,s4_23,s4_25,s4_27,s4_29]
theorem trans4filter : groups4.filter (fun S => decide (transcode 4 S)) = trans4 := by decide
theorem trans4class (H : T 4) : ∃ S ∈ trans4, Matches H.1 S := by
  obtain ⟨S,hs,hM⟩ := classify (H := H.1) (groups := groups4) (by
    refine ⟨s4_0,by decide,?_⟩
    intro c hc
    have he : c = [0,1,2,3] := by simpa [s4_0] using hc
    exact ⟨1,H.1.one_mem,by rw [he]; decide⟩) (step4 H.1)
  have ht : transcode 4 S := by
    apply (trans_iff (by decide) hM ?_).mp H.2
    intro c hc
    apply validU4 c
    have hall : ∀ S ∈ groups4, ∀ c ∈ S, c ∈ U4 := by decide
    exact hall S hs c hc
  exact ⟨S,by rw [← trans4filter]; exact List.mem_filter.mpr ⟨hs,decide_eq_true ht⟩,hM⟩
theorem reps4cover (H : T 4) : ∃ i : Fin 5, conjRel 4 H (reps4 i) := by
  obtain ⟨S,hs,hM⟩ := trans4class H
  simp only [trans4,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨0,?_⟩
    exact conjugate_codes hM match4_8 valid4_8 [0,1,2,3] [0,1,2,3] (by decide) (by decide) (by decide) (by decide)
  · refine ⟨0,?_⟩
    exact conjugate_codes hM match4_8 valid4_9 [0,1,3,2] [0,1,3,2] (by decide) (by decide) (by decide) (by decide)
  · refine ⟨0,?_⟩
    exact conjugate_codes hM match4_8 valid4_14 [0,2,1,3] [0,2,1,3] (by decide) (by decide) (by decide) (by decide)
  · refine ⟨4,?_⟩
    exact conjugate_codes hM match4_19 valid4_19 [0,1,2,3] [0,1,2,3] (by decide) (by decide) (by decide) (by decide)
  · refine ⟨2,?_⟩
    exact conjugate_codes hM match4_21 valid4_21 [0,1,2,3] [0,1,2,3] (by decide) (by decide) (by decide) (by decide)
  · refine ⟨2,?_⟩
    exact conjugate_codes hM match4_21 valid4_23 [0,2,3,1] [0,3,1,2] (by decide) (by decide) (by decide) (by decide)
  · refine ⟨3,?_⟩
    exact conjugate_codes hM match4_25 valid4_25 [0,1,2,3] [0,1,2,3] (by decide) (by decide) (by decide) (by decide)
  · refine ⟨2,?_⟩
    exact conjugate_codes hM match4_21 valid4_27 [0,2,1,3] [0,2,1,3] (by decide) (by decide) (by decide) (by decide)
  · refine ⟨1,?_⟩
    exact conjugate_codes hM match4_29 valid4_29 [0,1,2,3] [0,1,2,3] (by decide) (by decide) (by decide) (by decide)
def s5_0 : List Code := [[0,1,2,3,4],[1,2,3,4,0],[2,3,4,0,1],[3,4,0,1,2],[4,0,1,2,3]]
def s5_1 : List Code := [[0,1,2,3,4],[0,1,2,4,3],[0,1,3,2,4],[0,1,3,4,2],[0,1,4,2,3],[0,1,4,3,2],[0,2,1,3,4],[0,2,1,4,3],[0,2,3,1,4],[0,2,3,4,1],[0,2,4,1,3],[0,2,4,3,1],[0,3,1,2,4],[0,3,1,4,2],[0,3,2,1,4],[0,3,2,4,1],[0,3,4,1,2],[0,3,4,2,1],[0,4,1,2,3],[0,4,1,3,2],[0,4,2,1,3],[0,4,2,3,1],[0,4,3,1,2],[0,4,3,2,1],[1,0,2,3,4],[1,0,2,4,3],[1,0,3,2,4],[1,0,3,4,2],[1,0,4,2,3],[1,0,4,3,2],[1,2,0,3,4],[1,2,0,4,3],[1,2,3,0,4],[1,2,3,4,0],[1,2,4,0,3],[1,2,4,3,0],[1,3,0,2,4],[1,3,0,4,2],[1,3,2,0,4],[1,3,2,4,0],[1,3,4,0,2],[1,3,4,2,0],[1,4,0,2,3],[1,4,0,3,2],[1,4,2,0,3],[1,4,2,3,0],[1,4,3,0,2],[1,4,3,2,0],[2,0,1,3,4],[2,0,1,4,3],[2,0,3,1,4],[2,0,3,4,1],[2,0,4,1,3],[2,0,4,3,1],[2,1,0,3,4],[2,1,0,4,3],[2,1,3,0,4],[2,1,3,4,0],[2,1,4,0,3],[2,1,4,3,0],[2,3,0,1,4],[2,3,0,4,1],[2,3,1,0,4],[2,3,1,4,0],[2,3,4,0,1],[2,3,4,1,0],[2,4,0,1,3],[2,4,0,3,1],[2,4,1,0,3],[2,4,1,3,0],[2,4,3,0,1],[2,4,3,1,0],[3,0,1,2,4],[3,0,1,4,2],[3,0,2,1,4],[3,0,2,4,1],[3,0,4,1,2],[3,0,4,2,1],[3,1,0,2,4],[3,1,0,4,2],[3,1,2,0,4],[3,1,2,4,0],[3,1,4,0,2],[3,1,4,2,0],[3,2,0,1,4],[3,2,0,4,1],[3,2,1,0,4],[3,2,1,4,0],[3,2,4,0,1],[3,2,4,1,0],[3,4,0,1,2],[3,4,0,2,1],[3,4,1,0,2],[3,4,1,2,0],[3,4,2,0,1],[3,4,2,1,0],[4,0,1,2,3],[4,0,1,3,2],[4,0,2,1,3],[4,0,2,3,1],[4,0,3,1,2],[4,0,3,2,1],[4,1,0,2,3],[4,1,0,3,2],[4,1,2,0,3],[4,1,2,3,0],[4,1,3,0,2],[4,1,3,2,0],[4,2,0,1,3],[4,2,0,3,1],[4,2,1,0,3],[4,2,1,3,0],[4,2,3,0,1],[4,2,3,1,0],[4,3,0,1,2],[4,3,0,2,1],[4,3,1,0,2],[4,3,1,2,0],[4,3,2,0,1],[4,3,2,1,0]]
def s5_2 : List Code := [[0,1,2,3,4],[0,1,3,4,2],[0,1,4,2,3],[0,2,1,4,3],[0,2,3,1,4],[0,2,4,3,1],[0,3,1,2,4],[0,3,2,4,1],[0,3,4,1,2],[0,4,1,3,2],[0,4,2,1,3],[0,4,3,2,1],[1,0,2,4,3],[1,0,3,2,4],[1,0,4,3,2],[1,2,0,3,4],[1,2,3,4,0],[1,2,4,0,3],[1,3,0,4,2],[1,3,2,0,4],[1,3,4,2,0],[1,4,0,2,3],[1,4,2,3,0],[1,4,3,0,2],[2,0,1,3,4],[2,0,3,4,1],[2,0,4,1,3],[2,1,0,4,3],[2,1,3,0,4],[2,1,4,3,0],[2,3,0,1,4],[2,3,1,4,0],[2,3,4,0,1],[2,4,0,3,1],[2,4,1,0,3],[2,4,3,1,0],[3,0,1,4,2],[3,0,2,1,4],[3,0,4,2,1],[3,1,0,2,4],[3,1,2,4,0],[3,1,4,0,2],[3,2,0,4,1],[3,2,1,0,4],[3,2,4,1,0],[3,4,0,1,2],[3,4,1,2,0],[3,4,2,0,1],[4,0,1,2,3],[4,0,2,3,1],[4,0,3,1,2],[4,1,0,3,2],[4,1,2,0,3],[4,1,3,2,0],[4,2,0,1,3],[4,2,1,3,0],[4,2,3,0,1],[4,3,0,2,1],[4,3,1,0,2],[4,3,2,1,0]]
def s5_3 : List Code := [[0,1,2,3,4],[0,2,4,1,3],[0,3,1,4,2],[0,4,3,2,1],[1,0,4,3,2],[1,2,3,4,0],[1,3,0,2,4],[1,4,2,0,3],[2,0,3,1,4],[2,1,0,4,3],[2,3,4,0,1],[2,4,1,3,0],[3,0,2,4,1],[3,1,4,2,0],[3,2,1,0,4],[3,4,0,1,2],[4,0,1,2,3],[4,1,3,0,2],[4,2,0,3,1],[4,3,2,1,0]]
def s5_4 : List Code := [[0,1,2,3,4],[0,4,3,2,1],[1,0,4,3,2],[1,2,3,4,0],[2,1,0,4,3],[2,3,4,0,1],[3,2,1,0,4],[3,4,0,1,2],[4,0,1,2,3],[4,3,2,1,0]]
def U5 : List Code := s5_1
def groups5 : List (List Code) := [s5_0,s5_1,s5_2,s5_3,s5_4]
theorem validU5 : ∀ c ∈ U5, valid 5 c := by decide
theorem fullU5 : ∀ p : Equiv.Perm (Fin 5), code p ∈ U5 :=
  full_codes U5 validU5 (by decide) (by decide)
def e5_0_1 : Ext 5 groups5 s5_0 :=
  mkExt [0,1,2,4,3] s5_1 [[],[0],[5,0,2],[5,0,2,0],[0,5,0,2],[0,5,0,2,0],[4,0,3],[0,4,0,3],[3,0,5,0],[3,0,5],[0,3,0,5,0],[0,3,0,5],[0,2,0,4],[0,2,0,4,0],[0,2,0,3,0,2],[3,0,3,0,3],[2,0,5,0,4],[2,0,5,0,4,0],[2,0,4],[2,0,4,0],[2,0,3,0,2],[0,3,0,3,0,3],[0,2,0,5,0,4],[0,2,0,5,0,4,0],[3,0,4],[0,3,0,4],[3,0,3,0,2],[3,0,3,0,2,0],[0,3,0,3,0,2],[0,3,0,3,0,2,0],[2,0,5,0,2],[0,2,0,5,0,2],[2,0],[2],[0,2,0],[0,2],[0,3,0,5,0,4],[2,0,3,0,5],[5,0,3,0],[5,0,3],[4,0,5],[4,0,5,0],[3,0,5,0,4],[0,2,0,3,0,5],[0,5,0,3,0],[0,5,0,3],[0,4,0,5],[0,4,0,5,0],[4,0,5,0,4],[0,4,0,5,0,4],[0,2,0,4,0,5],[2,0,5,0,3],[2,0,4,0,5],[0,2,0,5,0,3],[2,0,3,0,3,0,2],[0,2,0,3,0,3,0,2],[4,0,4,0],[4,0,4],[0,4,0,4,0],[0,4,0,4],[0,5,0,5],[2,0,2],[0,3,0,3,0,5],[3,0,5,0,2],[3],[3,0],[5,0,5],[0,2,0,2],[3,0,3,0,5],[0,3,0,5,0,2],[0,3],[0,3,0],[0,5],[0,5,0],[0,4,0,2],[0,4,0,2,0],[2,0,3],[2,0,3,0],[0,3,0,3],[0,3,0,3,0],[0,2,0,5,0],[0,2,0,5],[3,0,5,0,3],[0,2,0,4,0,2],[0,4,0,5,0,3],[2,0,4,0,4],[0,2,0,3,0,3,0],[0,2,0,3,0,3],[5,0,4],[5,0,4,0],[4],[4,0],[3,0,2],[3,0,2,0],[4,0,5,0,2],[4,0,5,0,2,0],[5],[5,0],[4,0,2],[4,0,2,0],[0,2,0,3],[0,2,0,3,0],[3,0,3],[3,0,3,0],[2,0,5,0],[2,0,5],[0,3,0,5,0,3],[2,0,4,0,2],[4,0,5,0,3],[0,2,0,4,0,4],[2,0,3,0,3,0],[2,0,3,0,3],[0,5,0,4],[0,5,0,4,0],[0,4],[0,4,0],[0,3,0,2],[0,3,0,2,0],[0,4,0,5,0,2],[0,4,0,5,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e5_0_2 : Ext 5 groups5 s5_0 :=
  mkExt [0,1,3,2,4] s5_1 [[],[2,0,5],[0],[0,2,0,5],[2,0,5,0],[0,2,0,5,0],[5,0,2],[2,0,4,0,2],[5,0,2,0],[4,0,4],[0,3,0,5,0,3],[4,0,4,0],[0,5,0,2],[0,2,0,4,0,2],[0,5,0,2,0],[0,4,0,4],[3,0,5,0,3],[0,4,0,4,0],[3,0,3],[0,3,0,3],[3,0,3,0],[2,0,3,0,3,0,2],[0,3,0,3,0],[0,2,0,3,0,3,0,2],[4,0,3],[2,0,3,0,3],[0,4,0,3],[0,2,0,3,0,3],[2,0,3,0,3,0],[0,2,0,3,0,3,0],[3,0,5,0],[0,5,0,4,0],[3,0,5],[2],[0,5,0,4],[2,0],[0,3,0,5,0],[5,0,4,0],[0,3,0,5],[0,2],[5,0,4],[0,2,0],[4,0,5,0,3],[0,4,0,5,0,3],[0,2,0,4,0,4],[2,0,5,0,2],[2,0,4,0,4],[0,2,0,5,0,2],[0,2,0,4],[0,3,0,2,0],[0,2,0,4,0],[3,0,5,0,2],[0,3,0,2],[0,3,0,3,0,5],[0,2,0,3,0,2],[0,4,0,5,0,2,0],[3,0,3,0,3],[5,0,3],[0,4,0,5,0,2],[5,0,3,0],[2,0,5,0,4],[3,0],[2,0,5,0,4,0],[4,0,5,0],[3],[4,0,5],[0,4],[0,5,0,5],[0,4,0],[0,3,0,5,0,4],[2,0,2],[2,0,3,0,5],[2,0,4],[3,0,2,0],[2,0,4,0],[0,3,0,5,0,2],[3,0,2],[3,0,3,0,5],[2,0,3,0,2],[4,0,5,0,2,0],[0,3,0,3,0,3],[0,5,0,3],[4,0,5,0,2],[0,5,0,3,0],[0,2,0,5,0,4],[0,3,0],[0,2,0,5,0,4,0],[0,4,0,5,0],[0,3],[0,4,0,5],[4],[5,0,5],[4,0],[3,0,5,0,4],[0,2,0,2],[0,2,0,3,0,5],[5],[0,5],[5,0],[4,0,5,0,4],[0,5,0],[0,4,0,5,0,4],[4,0,2],[0,4,0,2],[4,0,2,0],[3,0,4],[0,4,0,2,0],[0,3,0,4],[0,2,0,3],[0,2,0,4,0,5],[0,2,0,3,0],[3,0,3,0,2],[2,0,5,0,3],[3,0,3,0,2,0],[2,0,3],[2,0,4,0,5],[2,0,3,0],[0,3,0,3,0,2],[0,2,0,5,0,3],[0,3,0,3,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e5_0_3 : Ext 5 groups5 s5_0 :=
  mkExt [0,1,3,4,2] s5_2 [[],[0],[0,0],[5,0,2,0],[5,0,2],[2,0,2,0,5],[2,0,4],[2,0,4,0],[4,0,5],[0,2,0,4],[0,4,0,5],[0,2,0,4,0],[2,0,2,0,4],[2,0,4,0,5],[0,2,0,4,0,5],[2,0,0],[2],[2,0],[0,2,0,0],[0,2,0],[0,2],[5,0,5],[0,0,2],[0,0,2,0],[0,5],[0,5,0],[0,2,0,3],[0,4,0,2,0],[0,4,0,2],[0,0,2,0,5],[3,0],[3,0,0],[3],[2,0,2],[2,0,2,0,0],[2,0,2,0],[0,0,5],[0,0,2,0,3],[0,0,5,0],[5,0,4,0],[2,0,5],[5,0,4],[0,2,0,2],[0,2,0,2,0,0],[0,2,0,2,0],[4],[4,0],[0,3],[5],[5,0],[2,0,3],[4,0,2,0],[4,0,2],[0,2,0,5],[0,4],[0,4,0],[0,0,3],[0,0,2,0,2],[2,0,2,0,2],[0,0,2,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e5_0_4 : Ext 5 groups5 s5_0 :=
  mkExt [0,1,4,2,3] s5_2 [[],[0,0],[0],[0,5,0,2],[3,0,5],[3,0,5,0],[5,0,2],[2,0,3,0],[2,0,3],[0,0,5,0,2],[0,3,0,5],[0,3,0,5,0],[3,0,5,0,5],[2,0,3,0,5],[0,3,0,5,0,5],[2,0],[2],[2,0,0],[0,0,2,0],[0,0,2,0,0],[0,0,2],[0,2,0],[0,2],[0,2,0,0],[0,0,5],[2,0,2],[0,0,5,0],[0,5,0,3,0],[0,3,0,2],[0,5,0,3],[0,4],[3,0],[3],[5,0,5],[5,0,5,0],[3,0,5,0,2],[0,5],[0,5,0],[0,3,0,4],[5,0,3,0],[5,0,3],[3,0,2],[0,0,5,0,5],[0,0,5,0,5,0],[2,0,3,0,2],[4],[2,0,4],[4,0],[5],[3,0,4],[5,0],[2,0,3,0,4],[2,0,5],[2,0,5,0],[0,0,4],[0,3,0],[0,3],[0,5,0,5],[0,5,0,5,0],[0,3,0,5,0,2]] (by decide) (by decide) (by decide) (by decide)
def e5_0_5 : Ext 5 groups5 s5_0 :=
  mkExt [0,1,4,3,2] s5_1 [[],[0,4,0,2,0,4],[0,2,0,2,0,2],[2,0,2,0,2],[4,0,2,0,4],[0],[0,3,0,4,0],[2,0,4,0,3],[0,2,0,3],[2,0,4,0,3,0],[0,2,0,3,0],[0,3,0,4],[4,0,5,0],[0,4,0,5,0],[5,0,2],[0,4,0,5],[0,5,0,2],[4,0,5],[0,2,0,4,0,3],[3,0,4,0],[2,0,3,0],[3,0,4],[2,0,3],[0,2,0,4,0,3,0],[2,0,2,0,4,0,3],[0,3,0,3],[0,4,0,4],[4,0,4],[3,0,3],[0,2,0,2,0,4,0,3],[0,5,0,5],[2,0],[0,2,0,4,0,5],[2],[3,0,2,0,2],[0,5,0,5,0],[0,2,0,3,0,4],[2,0,3,0,4],[3,0,4,0,3],[0,2,0,2,0,3],[0,3,0,4,0,3],[2,0,2,0,3],[0,2,0],[5,0,5],[0,3,0,2,0,2],[5,0,5,0],[2,0,4,0,5],[0,2],[2,0,2,0],[0,5],[0,3,0,2,0,4],[0,5,0],[3,0,4,0,5],[2,0,2],[4,0,3],[0,3,0,4,0,2,0],[5,0,4,0],[0,3,0,4,0,2],[5,0,4],[4,0,3,0],[4,0,2,0,2],[0,2,0,4,0],[3,0],[0,2,0,4],[3],[4,0,2,0,2,0],[0,3,0,5,0],[3,0,2,0,3],[0,4,0,2],[0,2,0,3,0,2],[0,4,0,2,0],[0,3,0,5],[0,4,0,2,0,3],[4,0,2,0,3],[2,0,4,0,2],[0,2,0,3,0,5],[0,2,0,4,0,2],[2,0,3,0,5],[0,3,0,2],[3,0,2],[2,0,5],[3,0,2,0],[0,2,0,5],[0,3,0,2,0],[0,4],[5,0,3,0],[0,2,0,2,0,4,0],[5,0,3],[0,2,0,2,0,4],[0,4,0],[4],[0,5,0,3,0],[2,0,2,0,4,0],[0,5,0,3],[2,0,2,0,4],[4,0],[5],[0,2,0,2,0],[0,3,0,4,0,5],[0,2,0,2],[3,0,2,0,4],[5,0],[3,0,4,0,2,0],[0,4,0,3],[0,5,0,4],[0,4,0,3,0],[0,5,0,4,0],[3,0,4,0,2],[3,0,5,0],[0,3,0,2,0,3],[4,0,2],[2,0,3,0,2],[4,0,2,0],[3,0,5],[0,4,0,2,0,2],[2,0,4,0],[0,3,0],[2,0,4],[0,3],[0,4,0,2,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e5_0_6 : Ext 5 groups5 s5_0 :=
  mkExt [0,2,1,3,4] s5_1 [[],[3,0,4],[2,0,5],[0,5,0,3],[4,0,2,0],[0,3,0,3,0,3],[0],[0,3,0,4],[0,2,0,5],[5,0,3],[0,4,0,2,0],[3,0,3,0,3],[2,0,5,0],[0,5,0,3,0],[0,2,0,5,0],[5,0,3,0],[4,0,5,0,2],[0,4,0,5,0,2],[4,0,2],[2,0,3,0,2],[0,4,0,2],[0,2,0,3,0,2],[4,0,5,0,2,0],[0,4,0,5,0,2,0],[5,0,2],[3,0,3,0,2],[2,0,4,0,2],[0,4,0,5,0],[0,2,0,3,0],[0,2,0,5,0,4,0],[5,0,2,0],[3,0,3,0,2,0],[4,0,4],[2],[2,0,5,0,3],[3,0,5],[0,3,0,5,0,3],[0,4,0,5],[4,0,4,0],[2,0],[0,3],[0,5,0,4],[0,2,0,3],[0,2,0,5,0,4],[0,2,0,4,0,5],[3,0,5,0],[0,3,0],[0,5,0,4,0],[0,5,0,2],[0,3,0,3,0,2],[0,2,0,4,0,2],[4,0,5,0],[2,0,3,0],[2,0,5,0,4,0],[0,5,0,2,0],[0,3,0,3,0,2,0],[0,4,0,4],[0,2],[0,2,0,5,0,3],[0,3,0,5],[3,0,5,0,3],[4,0,5],[0,4,0,4,0],[0,2,0],[3],[5,0,4],[2,0,3],[2,0,5,0,4],[2,0,4,0,5],[0,3,0,5,0],[3,0],[5,0,4,0],[3,0,3],[3,0,5,0,4],[0,3,0,3],[0,3,0,5,0,4],[4,0],[0,4,0],[3,0,3,0],[0,2,0,3,0,5],[2,0,3,0,3,0,2],[2,0,5,0,2],[0,2,0,2],[0,2,0,4,0,4],[0,3,0,3,0],[2,0,3,0,5],[0,2,0,3,0,3,0,2],[0,2,0,5,0,2],[2,0,2],[2,0,4,0,4],[4],[0,4],[5,0,5],[4,0,5,0,3],[0,5,0,5],[0,4,0,5,0,3],[5],[2,0,4],[0,5],[0,2,0,4],[3,0,2,0],[0,3,0,2,0],[5,0],[2,0,4,0],[4,0,5,0,4],[4,0,3],[0,3,0,5,0,2],[2,0,3,0,3],[0,5,0],[0,2,0,4,0],[0,4,0,5,0,4],[0,4,0,3],[3,0,5,0,2],[0,2,0,3,0,3],[3,0,2],[0,3,0,2],[3,0,3,0,5],[2,0,3,0,3,0],[0,3,0,3,0,5],[0,2,0,3,0,3,0]] (by decide) (by decide) (by decide) (by decide)
def e5_0_7 : Ext 5 groups5 s5_0 :=
  mkExt [0,2,1,4,3] s5_2 [[],[0,3,0,5],[2,0,4,0],[0],[5,0,3,0],[3,0,5],[0,4,0,2],[5,0,3],[3,0,4,0,3],[2,0,4],[4,0,2],[0,3,0,4,0,3],[3,0,4],[5,0,2],[0,3,0,4,0,2],[3,0,4,0],[2],[0,4,0,4],[4,0,5],[2,0],[0,3,0],[4,0,4,0,3],[0,4,0,4,0],[0,3],[0,3,0,4],[3,0,4,0,2],[2,0,3],[0,3,0,4,0],[4,0,4],[0,2],[2,0,4,0,4],[4,0,4,0],[3],[0,4,0,5],[0,2,0],[3,0],[3,0,3,0],[0,5],[4,0],[3,0,3],[0,4,0,3],[4,0,4,0,2],[0,5,0],[0,4,0,3,0],[5,0,4],[4],[3,0,4,0,4],[0,3,0,2],[5],[0,3,0,3,0],[0,4,0],[5,0],[4,0,3,0],[2,0,5],[0,3,0,3],[4,0,3],[2,0,4,0,3],[0,4],[3,0,2],[0,3,0,4,0,4]] (by decide) (by decide) (by decide) (by decide)
def e5_0_8 : Ext 5 groups5 s5_0 :=
  mkExt [0,2,3,1,4] s5_2 [[],[2,0,5],[4,0,2],[0,2,0,5],[0],[0,4,0,2],[0,0],[0,0,2,0,5],[5,0,4],[5,0,4,0],[4,0,2,0],[0,4,0,2,0],[0,4,0],[5,0,2,0],[0,2,0,2,0,0],[5,0,2],[2],[0,0,3],[0,2,0,2,0],[2,0,2,0,5],[2,0],[0,4],[2,0,0],[0,2,0,2],[2,0,4],[3,0,0],[2,0,2,0,2],[0,0,2,0,2,0],[2,0,4,0],[0,2,0],[4,0,5],[0,2],[3],[3,0],[0,0,2,0,2],[0,2,0,0],[4,0],[0,2,0,4],[2,0,2,0,0],[0,4,0,5],[0,0,2],[0,3],[2,0,2,0],[0,2,0,4,0],[0,0,2,0],[4],[5,0,5],[2,0,2],[5],[0,5],[0,0,5],[0,0,2,0,3],[5,0],[2,0,2,0,4],[2,0,3],[2,0,4,0,5],[0,5,0],[0,2,0,3],[0,0,5,0],[0,2,0,4,0,5]] (by decide) (by decide) (by decide) (by decide)
def e5_0_9 : Ext 5 groups5 s5_0 :=
  mkExt [0,2,3,4,1] s5_1 [[],[4,0,2],[3,0,3],[2,0,4,0],[5,0,0,4],[2,0,2,0,2,0],[2,0,4],[2,0,2,0,2],[0,4,0,2],[0],[0,2,0,4,0],[0,3,0,3],[4,0,0,5],[0,0,3,0,3],[0,2,0,2,0,2],[0,2,0,4],[0,0],[0,0,4,0,2],[0,0,0],[3,0,2,0,5],[2,0,3,0,5],[0,4,0,0,5],[0,0,2,0,4],[0,0,2,0,2,0,2],[0,5],[0,3,0,2],[0,2,0,3],[0,0,4,0],[0,4,0,0,4],[0,0,2,0,2,0],[0,0,4],[0,0,2,0,2],[5,0,2],[2],[3,0,4,0],[4,0,3],[0,3,0,0,5],[5,0,2,0],[3,0,2,0,2],[3,0,4],[2,0],[3,0,0,3],[2,0,0],[3,0,4,0,0],[0,0,3,0,5],[5,0,0,5],[4,0,3,0],[3,0,0,4,0,4],[3,0,0],[4,0,4,0,0],[0,0,3,0,2],[0,0,5],[5,0,3,0],[0,0,2,0,3],[0,2,0,0],[0,3,0,4,0,0],[2,0,3,0,2],[2,0,5],[0,4,0,3,0],[2,0,2,0,3],[4,0,4,0],[5,0,3],[0,3,0,4,0],[0,4,0,3],[3],[0,2],[3,0],[4,0,0,3],[0,2,0],[0,3,0,0,3],[4,0,4],[0,3,0,4],[4,0],[5,0,0,3],[2,0,2,0],[0,3,0,0],[5,0,4],[2,0,3,0,4],[0,3,0],[0,4,0,0,3],[0,0,2,0],[4,0,0],[0,4,0,4],[0,0,3,0,4],[3,0,0,4,0],[0,0,2,0,0],[0,0,4,0,3,0],[2,0,2,0,0],[3,0,5],[0,2,0,5],[4],[2,0,2],[0,3],[0,0,2],[3,0,0,4],[0,0,4,0,3],[5],[3,0,2],[2,0,3],[0,4,0],[4,0,0,4],[0,2,0,2,0],[0,4],[0,2,0,2],[0,0,3],[5,0],[0,3,0,0,4],[3,0,2,0],[3,0,0,5],[0,0,3,0],[0,0,4,0,4],[2,0,3,0],[5,0,0],[0,4,0,0],[4,0,5],[2,0,2,0,5],[0,3,0,5],[0,0,2,0,5],[3,0,2,0,0],[0,2,0,2,0,0]] (by decide) (by decide) (by decide) (by decide)
def e5_0_10 : Ext 5 groups5 s5_0 :=
  mkExt [0,2,4,1,3] s5_3 [[],[0],[0,0,0],[0,0],[0,0,5],[2],[0,4],[0,0,0,3],[0,0,0,5],[0,0,4],[3],[0,2],[0,5],[0,0,0,2],[0,0,3],[4],[5],[0,3],[0,0,0,4],[0,0,2]] (by decide) (by decide) (by decide) (by decide)
def e5_0_11 : Ext 5 groups5 s5_0 :=
  mkExt [0,2,4,3,1] s5_2 [[],[4,0,2,0],[0,2,0,3],[4,0,2],[2,0,3,0],[0],[0,0,3,0,4],[3,0,4],[0,3,0,4],[0,0],[2,0,3],[0,2,0,3,0],[0,5],[3,0,3],[0,3,0,2,0],[0,3,0,2],[2],[0,0,3,0],[2,0],[0,0,3],[3,0,3,0],[2,0,3,0,4],[0,2,0,4],[4,0,4],[3,0,3,0,4],[0,3,0,3],[0,0,5],[0,2,0,3,0,4],[2,0,5],[4,0,3],[0,2,0],[0,3,0,3,0],[3],[4,0,3,0],[3,0],[0,2],[0,0,4,0],[4,0],[0,4,0],[0,4],[0,0,3,0,5],[2,0,3,0,3],[0,0,4],[0,2,0,3,0,3],[3,0,5],[4],[0,3,0,5],[3,0,3,0,2],[5],[3,0,2,0],[0,0,3,0,3],[3,0,2],[0,3,0],[5,0],[3,0,3,0,3],[2,0,4],[0,2,0,5],[4,0,5],[0,3],[0,0,3,0,3,0]] (by decide) (by decide) (by decide) (by decide)
def e5_0_12 : Ext 5 groups5 s5_0 :=
  mkExt [0,3,1,2,4] s5_2 [[],[5,0,3],[2,0,5],[2,0,5,0],[0,0],[0,3,0,2],[0],[0,5,0,3],[3,0,2],[5,0,3,0],[2,0,3,0,4],[0,5,0,3,0],[0,3,0],[0,5,0,2],[0,0,5,0,5,0],[3,0,5],[2],[0,3],[2,0,3,0,2],[3,0,5,0],[2,0,0],[0,0,4],[2,0],[0,0,5,0,5],[5,0,2],[3,0],[0,5,0,5,0],[0,3,0,5,0,2],[2,0,3,0],[0,0,2,0,0],[2,0,3],[0,0,2],[3],[0,4],[0,5,0,5],[0,0,2,0],[2,0,4],[0,0,5,0,2],[5,0,5,0],[0,3,0,5],[0,2],[4,0],[3,0,5,0,2],[0,3,0,5,0],[0,2,0,0],[4],[0,2,0],[5,0,5],[5],[0,0,5],[0,5],[0,5,0],[3,0,4],[3,0,5,0,5],[5,0],[2,0,3,0,5],[2,0,2],[0,0,5,0],[0,3,0,4],[0,3,0,5,0,5]] (by decide) (by decide) (by decide) (by decide)
def e5_0_13 : Ext 5 groups5 s5_0 :=
  mkExt [0,3,1,4,2] s5_3 [[],[0,0,0],[0],[0,0],[0,0,5],[2],[0,0,0,4],[0,3],[0,5],[0,0,4],[3],[0,0,0,2],[0,0,0,5],[0,2],[0,0,3],[4],[5],[0,0,0,3],[0,4],[0,0,2]] (by decide) (by decide) (by decide) (by decide)
def e5_0_14 : Ext 5 groups5 s5_0 :=
  mkExt [0,3,2,1,4] s5_1 [[],[0,4,0,3,0],[0,4,0,2,0,4],[3,0,2,0],[0,5,0,4],[2,0,5],[0,2,0,2,0,2],[3,0,4,0,2],[2,0,2,0,2],[0,3,0,4,0,2],[0,5,0,4,0],[5,0,4,0],[4,0,2,0,4],[0,3,0,2,0],[0],[4,0,3,0],[0,2,0,5],[5,0,4],[3,0,4,0,2,0],[0,3,0,2],[0,4,0,3],[4,0,3],[3,0,2],[0,3,0,4,0,2,0],[0,3,0,4,0],[2,0,3,0,2],[2,0,4,0,3],[5,0,3],[4,0,2],[0,2,0,2,0,4,0],[0,2,0,3],[3,0,5],[2,0,4,0,3,0],[2],[4,0,2,0],[0,2,0,4,0,5],[0,2,0,3,0],[0,4,0],[0,3,0,4],[0,5,0,5,0],[0,2,0,2,0,4],[3,0,2,0,2],[3,0,5,0],[0,4],[0,3,0,2,0,3],[0,5,0,5],[5,0,3,0],[2,0],[4,0,5,0],[2,0,4],[0,4,0,5,0],[0,2,0,4],[0,3,0],[3,0],[5,0,2],[0,4,0,2,0,2,0],[0,4,0,5],[0,2,0,2,0,3],[0,3],[3,0,4,0,3],[0,5,0,2],[4,0,2,0,2,0],[4,0,5],[2,0,2,0,3],[3],[0,3,0,4,0,3],[0,4,0,2,0,2],[4,0,2,0,2],[2,0,4,0],[0,2,0,3,0,4],[0,2,0,4,0],[2,0,3,0,4],[0,2,0,4,0,3],[0,5,0,3],[3,0,4,0],[0,2,0,3,0,2],[2,0,2,0,4,0],[0,4,0,2],[2,0,3,0],[4,0],[3,0,4],[5,0,5,0],[2,0,2,0,4],[0,3,0,2,0,2],[2,0,3],[0,3,0,5],[0,2,0,4,0,3,0],[0,2],[0,4,0,2,0],[2,0,4,0,5],[4],[0,3,0,5,0],[0,5,0,3,0],[0,2,0],[3,0,2,0,3],[5,0,5],[5],[0,4,0,2,0,3],[0,2,0,2,0],[2,0,2,0],[4,0,2,0,3],[0,5],[0,3,0,4,0,5],[2,0,4,0,2],[0,2,0,2],[2,0,2,0,4,0,3],[0,2,0,3,0,5],[0,3,0,3],[3,0,2,0,4],[0,3,0,2,0,4],[5,0],[0,4,0,4],[0,5,0],[4,0,4],[0,2,0,4,0,2],[3,0,4,0,5],[2,0,3,0,5],[3,0,3],[2,0,2],[0,2,0,2,0,4,0,3]] (by decide) (by decide) (by decide) (by decide)
def e5_0_15 : Ext 5 groups5 s5_0 :=
  mkExt [0,3,2,4,1] s5_2 [[],[0,3,0,2],[3,0,3,0,4],[2,0,4],[0,2,0,4],[4,0,3],[3,0,2,0],[0],[4,0,3,0],[3,0,2],[0,0],[0,3,0,2,0],[4,0,2],[0,5],[0,2,0,3,0,4],[0,0,3,0,5],[2],[0,3,0,3,0],[0,0,4],[3,0,4],[0,3,0,3],[0,0,4,0],[4,0,2,0],[2,0],[0,3,0],[0,0,3,0],[3,0],[0,2,0,3,0,3],[0,0,3],[2,0,5],[3,0,3,0,2],[0,2,0,5],[3],[2,0,3,0,3],[0,3],[4,0,4],[3,0,3,0,3],[2,0,3],[0,0,5],[4,0],[2,0,3,0],[0,2,0],[3,0,5],[0,0,3,0,3,0],[0,2],[4],[0,0,3,0,3],[0,3,0,4],[5],[0,2,0,3],[2,0,3,0,4],[0,4],[0,0,3,0,4],[3,0,3],[0,3,0,5],[5,0],[3,0,3,0],[0,4,0],[4,0,5],[0,2,0,3,0]] (by decide) (by decide) (by decide) (by decide)
def e5_0_16 : Ext 5 groups5 s5_0 :=
  mkExt [0,3,4,1,2] s5_2 [[],[3,0,2],[5,0,4],[2,0,5,0,2],[2,0,3],[4,0,5,0],[4,0,5],[0,5,0,4],[0],[0,2,0,3],[3,0,2,0],[0,2,0,5,0,2],[2,0,2,0,3],[0,5,0,3],[0,2,0,5,0],[0,4],[2],[4,0,2],[5,0,5,0],[0,2,0,5],[0,4,0],[2,0],[5,0,5],[2,0,5,0,4],[3,0],[0,5],[0,2,0,2],[0,2,0,5,0,5],[0,2,0,2,0],[5,0,2,0],[5,0,2],[2,0,4],[3],[4,0,3],[0,5,0],[2,0,2,0,5],[5,0,3],[2,0,5,0],[3,0,2,0,5],[0,5,0,5,0],[4,0],[2,0,5],[0,2,0],[0,2,0,5,0,4],[0,5,0,5],[4],[0,2],[3,0,4],[5],[2,0,2],[0,3,0],[0,5,0,2],[0,3],[0,2,0,4],[3,0,5],[3,0,2,0,2],[5,0],[2,0,5,0,5],[2,0,2,0],[0,5,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e5_0_17 : Ext 5 groups5 s5_0 :=
  mkExt [0,3,4,2,1] s5_1 [[],[2,0,2,0,0,3],[0,2,0,0,4],[4,0,5,0,3],[0,5,0,5],[3,0,2],[0,2,0,5,0,2],[0,0],[3,0,5,0,4],[0,0,3,0,2],[0,3,0,2,0],[0,2,0,3],[0,3,0,2],[0,0,5,0,5],[2,0,3],[3,0,2,0],[2,0,5,0,2],[0],[0,0,2,0,3],[2,0,0,4],[4,0,0,2],[5,0,5],[0,0,0],[0,0,2,0,5,0,2],[0,0,3,0],[0,2,0,2],[5,0,0,2],[0,5],[5,0,4],[0,0,2,0,5,0],[3,0,3,0],[4,0,2],[0,0,2,0,5],[2],[0,3,0,4],[5,0,0,2,0],[0,5,0,0],[4,0,0,5],[2,0,0],[0,2,0,0,5],[3,0,3,0,0],[0,0,3,0,0],[3,0,5,0,2],[2,0],[0,0,5,0,2],[0,5,0],[0,0,3],[3,0,3],[4,0,5,0,2],[3,0],[0,0,5,0,4],[2,0,5,0],[2,0,0,3],[4,0,3],[0,4],[0,0,3,0,3,0],[4,0,0,4],[2,0,0,3,0],[2,0,5],[0,0,2],[0,5,0,3],[0,0,2,0],[5,0,2],[4,0,3,0],[3],[0,0,3,0,3],[0,2,0,0,2],[0,3,0,5],[5,0,0,5],[0,5,0,0,4],[2,0,2,0,0,5],[3,0,0],[5,0,3,0,0],[0,5,0,4],[0,0,5],[0,5,0,0,2],[0,0,2,0,2],[4,0,0],[0,2,0],[5,0,3],[4,0],[0,3,0,3],[3,0,5,0],[0,0,5,0],[3,0,5],[2,0,0,2],[0,3,0,3,0,0],[2,0,4],[0,2,0,0],[5,0,0,4],[4],[0,3,0,3,0],[0,0,3,0,4],[2,0,5,0,3],[5,0,3,0],[0,2],[5],[0,2,0,0,3],[0,2,0,5,0],[3,0,5,0,3],[0,3,0],[2,0,2],[0,0,3,0,5],[5,0,0],[2,0,5,0,4],[0,3,0,0],[0,5,0,0,5],[2,0,0,5],[4,0,5,0],[0,0,5,0,3],[0,3],[2,0,2,0],[0,5,0,2],[5,0],[2,0,2,0,0],[0,0,4],[0,2,0,5],[4,0,5],[3,0,4],[0,2,0,0,3,0]] (by decide) (by decide) (by decide) (by decide)
def e5_0_18 : Ext 5 groups5 s5_0 :=
  mkExt [0,4,1,2,3] s5_1 [[],[5,0,3],[4,0,4],[3,0,0,2],[0,3,0,5],[0,3,0,4,0,3],[3,0,5],[3,0,4,0,3],[2,0,0,3],[0,0,0],[0,4,0,0,5],[2,0,5,0,4],[4,0,0,5],[0,0,4,0,4],[2,0,0,5,0,5],[2,0,4,0,5],[0,0],[0,0,5,0,3],[0],[0,5,0,3],[0,4,0,4],[0,3,0,0,2],[0,0,3,0,5],[0,0,3,0,4,0,3],[2,0],[5,0,4,0],[4,0,5,0],[0,0,5,0,2],[0,3,0,0],[0,5,0,5,0,0],[0,0,4],[0,0,3,0,3],[0,3],[2],[4,0,0,2],[5,0,4],[0,4,0,0,3],[0,4,0,2],[0,5,0,5],[4,0,5],[3,0,2],[3,0,0,3],[2,0,0],[4,0,5,0,0],[0,0,4,0],[0,3,0],[3,0,4,0,5],[0,5,0,5,0],[3,0,0],[5,0,5,0,0],[0,0,4,0,3],[0,0,5],[0,5,0,2],[0,0,3,0,4],[0,0,5,0],[0,0,3,0,4,0],[0,4,0],[3,0],[4,0,0,3,0],[5,0,5,0],[0,3,0,3],[0,4],[0,3,0,0,4],[2,0,0,4],[3],[2,0,3],[4,0,2],[4,0,0,3],[0,0,5,0,0],[0,4,0,0],[5,0,5],[2,0,5,0,5],[5,0,2],[0,3,0,4],[3,0,4,0,2],[0,4,0,0,4],[0,5],[0,4,0,3],[2,0,5,0,2],[0,3,0,0,5],[0,5,0,0],[4,0,0],[2,0,0,5],[0,0,4,0,5],[0,3,0,4,0],[0,5,0],[0,3,0,0,5,0],[2,0,0,5,0],[4,0],[2,0,4,0],[4],[3,0,3],[2,0,4],[0,0,2],[3,0,0,4],[0,0,5,0,4],[5],[4,0,3],[3,0,4],[2,0,0,2],[4,0,0,4],[2,0,0,5,0,4],[2,0,5],[2,0,4,0,3],[0,0,3],[0,2],[0,4,0,0,2],[0,5,0,4],[3,0,0,5],[0,0,4,0,2],[0,0,5,0,5],[0,4,0,5],[5,0,0],[0,3,0,0,3],[5,0],[3,0,4,0],[2,0,5,0],[0,0,3,0],[3,0,0,5,0],[0,0,5,0,5,0]] (by decide) (by decide) (by decide) (by decide)
def e5_0_19 : Ext 5 groups5 s5_0 :=
  mkExt [0,4,1,3,2] s5_2 [[],[4,0,5,0],[0,5,0,3],[5,0,3],[3,0,4,0,0],[0,0],[0,4,0,5],[4,0,5],[3,0,4,0],[0],[3,0,4],[0,4,0,5,0],[2,0],[4,0,4],[0,5,0,4,0],[0,0,4,0,3],[2],[0,3,0,0],[2,0,0],[0,3],[4,0,4,0,0],[4,0,4,0],[0,5,0,4],[0,3,0],[5,0,4,0],[0,0,4,0,4],[0,5],[0,0,4,0,4,0],[3,0],[5,0,4],[0,5,0],[3,0,5,0,3],[3],[0,4,0,3],[3,0,0],[0,0,2],[0,4,0,0],[4,0,0],[3,0,3],[0,0,4],[0,4,0],[3,0,5,0,4],[0,4],[0,4,0,5,0,3],[4,0],[4],[0,0,4,0],[4,0,5,0,3],[5],[3,0,5,0],[0,4,0,4],[4,0,3],[0,0,3,0,0],[0,2],[0,4,0,4,0],[3,0,5],[0,0,3,0],[5,0],[0,0,3],[0,4,0,4,0,0]] (by decide) (by decide) (by decide) (by decide)
def e5_0_20 : Ext 5 groups5 s5_0 :=
  mkExt [0,4,2,1,3] s5_2 [[],[0,0,4,0,3],[5,0,4,0],[3,0,5],[0,5,0,4],[5,0,4],[3,0,5,0],[0,0],[0,4,0,3],[4,0,3],[0],[0,5,0,4,0],[5,0,3],[2,0],[0,0,4,0,4,0],[0,4,0],[2],[3,0,5,0,3],[0,4],[4,0,5],[0,0,4,0,4],[0,4,0,0],[4,0,5,0],[2,0,0],[0,0,3,0,0],[0,3,0,0],[3,0,0],[0,4,0,5,0,3],[0,3],[3,0],[4,0,5,0,3],[0,0,3,0],[3],[3,0,5,0,4],[0,0,3],[0,3,0],[0,4,0,4,0],[3,0,4],[0,5],[4,0,0],[3,0,4,0,0],[0,5,0],[4,0],[0,4,0,4,0,0],[0,0,2],[4],[0,4,0,4],[3,0,4,0],[5],[0,5,0,3],[4,0,4,0],[0,0,4],[0,4,0,5],[4,0,4],[0,0,4,0],[0,2],[4,0,4,0,0],[3,0,3],[5,0],[0,4,0,5,0]] (by decide) (by decide) (by decide) (by decide)
def e5_0_21 : Ext 5 groups5 s5_0 :=
  mkExt [0,4,2,3,1] s5_1 [[],[0,3,0,4,0],[2,0,2,0,4,0,3],[0,5,0,5],[2,0,2,0],[4,0,3],[0,4,0,3,0],[2,0,3,0,2],[5,0,5,0],[0,5,0,5,0],[0,2,0,3,0,2],[4,0,3,0],[0,2,0,2],[0,3,0,2,0,3],[3,0,4],[0,3,0,4],[3,0,2,0,3],[2,0,2],[0,2,0,2,0],[0,4,0,3],[3,0,4,0],[0],[5,0,5],[0,2,0,2,0,4,0,3],[0,4,0,2,0,4],[2,0,4,0,3],[0,3,0,3],[2,0],[0,5],[0,3,0,4,0,2,0],[3,0,2,0],[5,0,3],[0,2,0,2,0,3],[2],[0,2,0,4],[0,3,0,4,0,2],[0,2,0,3,0,5],[5,0,3,0],[0,4,0,5],[2,0,4,0,3,0],[0,2,0,4,0],[0,5,0],[4,0,2,0,3],[3,0,2],[0,4,0,5,0],[2,0,2,0,2],[2,0,3,0,4],[4,0,4],[0,5,0,4],[4,0,2],[0,3,0,2,0,2],[3,0,2,0,2],[0,4,0,2],[5,0,4],[2,0,5],[0,2,0,2,0,4,0],[3,0,4,0,3],[0,2,0,4,0,5],[3,0],[5,0,4,0],[2,0,2,0,4],[0,2,0,2,0,4],[0,3],[4,0,2,0],[3],[0,4,0,2,0],[2,0,2,0,4,0],[0,2,0,5],[0,3,0],[0,5,0,4,0],[0,3,0,4,0,3],[2,0,4,0,5],[0,3,0,4,0,5],[3,0,5,0],[2,0,3,0],[0,2,0,3,0],[0,3,0,5,0],[3,0,4,0,5],[2,0,4,0,2],[0,4],[5,0,2],[0,2,0,3],[4,0,2,0,2],[0,3,0,2,0,4],[4,0],[0,4,0],[0,4,0,2,0,2,0],[3,0,5],[4,0,2,0,2,0],[0,3,0,5],[4],[0,2,0,4,0,2],[0,4,0,2,0,2],[3,0,2,0,4],[0,5,0,2],[2,0,3],[5],[3,0,4,0,2,0],[0,2,0,4,0,3],[4,0,2,0,4],[0,2,0],[3,0,3],[0,4,0,2,0,3],[0,3,0,2],[4,0,5,0],[0,2,0,2,0,2],[0,2,0,3,0,4],[0,4,0,4],[0,5,0,3],[0,3,0,2,0],[2,0,4],[3,0,4,0,2],[2,0,2,0,3],[0,2],[0,5,0,3,0],[2,0,3,0,5],[2,0,4,0],[5,0],[4,0,5],[0,2,0,4,0,3,0]] (by decide) (by decide) (by decide) (by decide)
def e5_0_22 : Ext 5 groups5 s5_0 :=
  mkExt [0,4,3,1,2] s5_1 [[],[0,4,0,4,0,4],[0,5,0,0,3],[0,4,0,5],[3,0,4,0,2],[5,0,4],[2,0,0,5,0,2],[0,0],[0,2,0,2],[0,0,5,0,4],[0,2,0,0,4],[3,0,0,5],[2,0,4,0,3],[0,0,2,0,2],[4,0,5],[5,0,0,3],[4,0,4,0,4],[0,0,0],[0,0,4,0,5],[2,0,0,4],[0,5,0,4],[2,0,2],[0],[0,0,4,0,4,0,4],[0,4,0,0],[3,0,0,4],[5,0,0,2],[3,0,2],[2,0],[0,2,0,5,0,0],[4,0,4,0,2],[0,4],[0,0,4,0,2],[2],[3,0,2,0],[0,5,0,2,0],[0,2,0,0,2],[0,5,0,2],[2,0,0],[0,2,0,5,0],[3,0,0,4,0],[0,4,0],[0,2,0,5],[4,0,3],[0,0,2,0,4],[3,0,4,0,3],[0,0,3],[5,0,5],[0,4,0,4],[5,0,3],[0,0,2,0],[4,0,4,0,3],[2,0,0,3],[0,5],[3,0],[0,4,0,4,0,0],[0,5,0],[2,0,4,0,0],[4,0,2],[0,0,2],[4,0,2,0],[0,0,4,0,3],[2,0,4],[0,2,0,3],[3],[0,0,5,0,5],[0,5,0,0],[2,0,4,0],[5,0,0,5],[0,2,0,0,5],[0,4,0,4,0],[3,0,0],[2,0,5,0,0],[3,0,4,0],[0,0,5],[0,2,0,0,3],[0,0,4,0,4],[4,0,0],[3,0,0,3],[2,0,5],[0,3],[2,0,4,0,4],[0,2,0,4],[0,0,2,0,3],[5,0,2],[2,0,0,2],[0,0,4,0,4,0],[4,0],[0,5,0,0,5],[2,0,5,0],[4],[2,0,0,5,0,5],[0,0,5,0],[5,0,2,0],[0,4,0,2],[3,0,4],[5],[0,5,0,0,2],[2,0,0,5,0],[0,2,0],[0,0,4,0,0],[4,0,4],[0,0,5,0,2],[5,0,0],[4,0,4,0],[0,0,4,0],[0,2,0,0],[2,0,0,5],[0,4,0,3],[0,0,2,0,5],[3,0,5],[0,5,0,5],[3,0,4,0,4],[2,0,3],[4,0,4,0,0],[0,0,4],[3,0,0,2],[0,2],[5,0],[0,0,5,0,2,0]] (by decide) (by decide) (by decide) (by decide)
def e5_0_23 : Ext 5 groups5 s5_0 :=
  mkExt [0,4,3,2,1] s5_4 [[],[0],[0,5],[2],[0,4],[3],[0,3],[4],[5],[0,2]] (by decide) (by decide) (by decide) (by decide)
def es5_0 : List (Ext 5 groups5 s5_0) := [e5_0_1,e5_0_2,e5_0_3,e5_0_4,e5_0_5,e5_0_6,e5_0_7,e5_0_8,e5_0_9,e5_0_10,e5_0_11,e5_0_12,e5_0_13,e5_0_14,e5_0_15,e5_0_16,e5_0_17,e5_0_18,e5_0_19,e5_0_20,e5_0_21,e5_0_22,e5_0_23]
theorem cover5_0 : List.Perm U5 (s5_0 ++ es5_0.flatMap (fun e => coset s5_0 e.g)) := by decide
def es5_1 : List (Ext 5 groups5 s5_1) := []
theorem cover5_1 : List.Perm U5 (s5_1 ++ es5_1.flatMap (fun e => coset s5_1 e.g)) := by decide
def e5_2_1 : Ext 5 groups5 s5_2 :=
  mkExt [0,1,2,4,3] s5_1 [[],[0],[0,3],[2],[3],[0,2],[0,4],[4],[5],[0,6],[0,5],[6],[7],[0,10],[0,11],[8],[9],[0,12],[0,7],[10],[11],[0,8],[0,9],[12],[0,13],[13],[14],[0,15],[0,14],[15],[16],[0,16],[0,18],[17],[18],[0,17],[0,22],[19],[20],[0,23],[0,24],[21],[22],[0,19],[0,20],[23],[24],[0,21],[25],[0,25],[0,27],[26],[27],[0,26],[0,28],[28],[29],[0,30],[0,29],[30],[31],[0,34],[0,35],[32],[33],[0,36],[0,31],[34],[35],[0,32],[0,33],[36],[0,49],[37],[38],[0,50],[0,51],[39],[40],[0,52],[0,53],[41],[42],[0,54],[0,55],[43],[44],[0,56],[0,57],[45],[46],[0,58],[0,59],[47],[48],[0,60],[49],[0,37],[0,38],[50],[51],[0,39],[0,40],[52],[53],[0,41],[0,42],[54],[55],[0,43],[0,44],[56],[57],[0,45],[0,46],[58],[59],[0,47],[0,48],[60]] (by decide) (by decide) (by decide) (by decide)
def es5_2 : List (Ext 5 groups5 s5_2) := [e5_2_1]
theorem cover5_2 : List.Perm U5 (s5_2 ++ es5_2.flatMap (fun e => coset s5_2 e.g)) := by decide
def e5_3_1 : Ext 5 groups5 s5_3 :=
  mkExt [0,1,2,4,3] s5_1 [[],[0],[5,0,5],[2,0,4],[4,0,3],[3,0,2],[4,0,4],[5,0,7],[0,2],[0,2,0],[2],[2,0],[3,0],[3],[2,0,3],[4,0,2],[0,4,0],[0,4],[0,3,0],[0,3],[3,0,4],[5,0,6],[4,0],[4],[3,0,9],[2,0,17],[0,5,0],[0,5],[5,0],[5],[5,0,3],[4,0,16],[6,0],[6],[0,6,0],[0,6],[7],[7,0],[0,8],[0,8,0],[4,0,15],[2,0,20],[0,7],[0,7,0],[8],[8,0],[5,0,2],[3,0,12],[2,0,5],[3,0,13],[9],[9,0],[0,9],[0,9,0],[0,10],[10],[3,0,15],[4,0,20],[2,0,8],[5,0,13],[4,0,19],[2,0,7],[0,12,0],[0,12],[11],[11,0],[5,0,15],[3,0,16],[12,0],[12],[0,11],[0,11,0],[0,17],[0,17,0],[13,0],[13],[2,0,13],[3,0,5],[2,0,16],[5,0,17],[4,0,11],[3,0,6],[0,18],[14],[0,19,0],[0,19],[15],[15,0],[5,0,20],[4,0,12],[16],[16,0],[3,0,8],[5,0,19],[0,20,0],[0,20],[17],[17,0],[0,13,0],[0,13],[3,0,17],[2,0,9],[3,0,19],[4,0,7],[5,0,9],[2,0,12],[18],[0,14],[19,0],[19],[0,15],[0,15,0],[4,0,8],[5,0,11],[0,16],[0,16,0],[2,0,11],[4,0,6],[20,0],[20]] (by decide) (by decide) (by decide) (by decide)
def e5_3_2 : Ext 5 groups5 s5_3 :=
  mkExt [0,1,3,2,4] s5_1 [[],[5,0,5],[0],[9,0,6],[17,0,7],[13,0,8],[17,0,6],[0,3],[5,0,8],[13,0,7],[2],[9,0,5],[13,0,5],[3],[9,0,7],[17,0,8],[0,2],[5,0,6],[9,0,8],[5,0,7],[13,0,6],[0,4],[17,0,5],[4],[13,0,18],[0,5,0],[17,0,14],[5,0],[0,5],[5],[0,7],[17,0,15],[0,7,0],[6],[13,0,20],[6,0],[7],[13,0,17],[7,0],[0,6],[17,0,16],[0,6,0],[8,0],[0,8,0],[8],[17,0,13],[0,8],[13,0,19],[9,0],[13,0,14],[9],[0,13],[5,0,18],[0,13,0],[5,0,17],[10],[13,0,16],[0,14,0],[10,0],[0,14],[0,15,0],[11,0],[0,15],[5,0,19],[11],[13,0,13],[0,16],[13,0,15],[0,16,0],[12],[5,0,20],[12,0],[0,9,0],[17,0,18],[0,9],[13],[9,0,14],[13,0],[9,0,15],[0,10],[17,0,20],[14,0],[0,10,0],[14],[15,0],[0,11,0],[15],[9,0,13],[0,11],[17,0,19],[16],[17,0,17],[16,0],[0,12],[9,0,16],[0,12,0],[17],[0,17],[17,0],[5,0,14],[0,17,0],[9,0,18],[0,18,0],[18,0],[0,18],[9,0,19],[18],[5,0,13],[9,0,17],[19],[5,0,16],[0,20,0],[19,0],[0,20],[5,0,15],[0,19],[9,0,20],[20,0],[0,19,0],[20]] (by decide) (by decide) (by decide) (by decide)
def e5_3_3 : Ext 5 groups5 s5_3 :=
  mkExt [0,1,3,4,2] s5_1 [[],[3,0,4],[7,0,17],[0],[0,0],[4,0,3],[2,0],[7,0,19],[0,4,0],[2,0,0],[2],[0,4],[4,0,4],[3],[0,2],[0,0,4],[7,0,18],[3,0],[0,3],[3,0,2],[4,0],[0,3,0],[0,0,2],[4],[4,0,13],[0,5],[5,0],[3,0,17],[7,0,4],[5],[6,0,0],[0,0,7],[0,8],[6],[6,0],[3,0,20],[7],[4,0,16],[0,6,0],[7,0],[0,0,8],[0,6],[3,0,19],[0,7],[8],[0,0,6],[7,0,3],[0,7,0],[0,17],[9,0],[9],[0,17,0],[3,0,13],[0,0,13],[0,18,0],[10],[4,0,11],[0,0,14],[0,18],[10,0],[11,0],[0,19],[7,0,10],[3,0,14],[11],[0,19,0],[7,0,11],[4,0,10],[0,0,15],[12],[12,0],[0,20],[0,9,0],[0,0,17],[7,0,8],[13],[0,9],[4,0,17],[0,10],[7,0,5],[14,0],[0,10,0],[3,0,8],[14],[4,0,19],[15,0],[15],[0,12],[0,12,0],[0,0,20],[16],[0,0,19],[4,0,18],[16,0],[0,11],[3,0,6],[17],[7,0,16],[0,0,9],[17,0],[4,0,5],[0,13],[18,0],[0,0,10],[7,0,13],[0,14],[18],[3,0,12],[0,16],[19],[3,0,11],[0,16,0],[0,0,11],[19,0],[3,0,10],[0,15,0],[0,15],[0,0,12],[4,0,8],[20]] (by decide) (by decide) (by decide) (by decide)
def e5_3_4 : Ext 5 groups5 s5_3 :=
  mkExt [0,1,4,2,3] s5_1 [[],[4,0,2],[6,0,9],[0,0],[0],[2,0,4],[0,3],[6,0,10],[4,0,4],[2,0],[2],[0,0,4],[0,4,0],[3],[3,0],[0,4],[6,0,11],[3,0,0],[0,0,3],[4,0],[2,0,3],[0,2,0],[0,2],[4],[2,0,17],[5,0],[0,5],[4,0,9],[6,0,2],[5],[6,0],[0,7],[0,0,8],[6],[2,0,18],[4,0,12],[7],[2,0,19],[4,0,11],[0,8,0],[0,8],[0,0,6],[0,6,0],[0,0,7],[8],[0,6],[6,0,4],[8,0],[0,0,17],[0,13,0],[9],[6,0,6],[4,0,17],[0,13],[0,14,0],[10],[10,0],[0,14],[0,0,18],[6,0,5],[0,16],[0,0,19],[6,0,7],[11,0],[11],[2,0,6],[12,0],[2,0,7],[0,15],[12],[4,0,18],[0,0,20],[13,0],[0,17],[0,17,0],[13],[0,0,9],[2,0,9],[0,0,10],[14,0],[0,18],[2,0,12],[4,0,15],[14],[2,0,10],[0,20,0],[15],[0,0,12],[6,0,14],[0,20],[16],[0,19],[0,19,0],[6,0,16],[16,0],[4,0,14],[17],[6,0,19],[0,9],[4,0,5],[17,0],[0,0,13],[2,0,16],[0,10],[0,10,0],[18,0],[18],[4,0,6],[0,0,16],[19],[19,0],[0,11,0],[0,11],[6,0,18],[0,12,0],[20,0],[0,0,15],[0,12],[2,0,15],[20]] (by decide) (by decide) (by decide) (by decide)
def e5_3_5 : Ext 5 groups5 s5_3 :=
  mkExt [0,1,4,3,2] s5_1 [[],[2,0,3],[8,0,13],[4,0,2],[3,0,4],[0],[3,0,2],[0,4,0],[2,0],[0,4],[2],[4,0,3],[0,3],[3],[4,0,4],[3,0],[8,0,15],[0,3,0],[4,0],[2,0,4],[0,2],[8,0,14],[0,2,0],[4],[0,5],[4,0,9],[3,0,17],[2,0,13],[8,0,3],[5],[8,0,4],[6,0],[0,8,0],[6],[0,8],[2,0,14],[7],[0,7],[2,0,15],[0,7,0],[3,0,18],[7,0],[0,6,0],[4,0,10],[8],[3,0,20],[8,0],[0,6],[4,0,13],[0,17],[9],[0,17,0],[9,0],[3,0,9],[2,0,7],[10],[0,18],[10,0],[0,18,0],[8,0,17],[0,20,0],[4,0,16],[11,0],[2,0,6],[11],[0,20],[8,0,18],[0,19],[3,0,11],[12],[2,0,8],[4,0,14],[0,13,0],[13,0],[8,0,11],[13],[4,0,17],[0,13],[14,0],[0,14,0],[3,0,8],[0,14],[2,0,11],[14],[0,16],[2,0,10],[15],[4,0,20],[15,0],[0,16,0],[16],[3,0,7],[0,15],[8,0,10],[0,15,0],[16,0],[17],[8,0,7],[0,9,0],[2,0,17],[0,9],[17,0],[0,10],[3,0,16],[18,0],[4,0,6],[18],[0,10,0],[4,0,7],[19],[2,0,18],[0,12],[3,0,15],[8,0,8],[20,0],[8,0,6],[0,11,0],[3,0,14],[0,11],[20]] (by decide) (by decide) (by decide) (by decide)
def es5_3 : List (Ext 5 groups5 s5_3) := [e5_3_1,e5_3_2,e5_3_3,e5_3_4,e5_3_5]
theorem cover5_3 : List.Perm U5 (s5_3 ++ es5_3.flatMap (fun e => coset s5_3 e.g)) := by decide
def e5_4_1 : Ext 5 groups5 s5_4 :=
  mkExt [0,1,2,4,3] s5_1 [[],[0],[3,0,3],[0,6,0,10],[0,3,0,3],[6,0,10],[2,0,2],[0,2,0,2],[6,0,9,0],[6,0,9],[0,6,0,9,0],[0,6,0,9],[0,4,0,8],[0,4,0,8,0],[4,0,7],[0,3,0,4],[0,2,0],[0,2],[4,0,8],[4,0,8,0],[0,4,0,7],[3,0,4],[2,0],[2],[6,0,8],[0,6,0,8],[0,3,0],[0,3],[3,0],[3],[0,2,0,8],[2,0,8],[4,0],[4],[0,4,0],[0,4],[0,4,0,2,0],[0,4,0,2],[3,0,2,0],[3,0,2],[2,0,7],[0,6,0,7],[4,0,2,0],[4,0,2],[0,3,0,2,0],[0,3,0,2],[0,2,0,7],[6,0,7],[0,6,0,2],[6,0,2],[0,2,0,9,0],[0,2,0,9],[2,0,9,0],[2,0,9],[0,5],[5],[0,4,0,3],[2,0,10],[4,0,3],[0,2,0,10],[0,3,0,7],[4,0,4],[3,0,8],[3,0,8,0],[6],[6,0],[3,0,7],[0,4,0,4],[0,3,0,8],[0,3,0,8,0],[0,6],[0,6,0],[0,9],[0,9,0],[0,2,0,3],[0,2,0,3,0],[4,0,6],[0,4,0,10],[0,6,0,6],[3,0,9],[2,0,6],[0,4,0,9],[2,0,3,0,8],[0,2,0,3,0,2],[6,0,3],[6,0,3,0],[7],[7,0],[3,0,10],[0,3,0,6],[8],[8,0],[6,0,4],[0,2,0,4],[0,10,0],[0,10],[9],[9,0],[2,0,3],[2,0,3,0],[0,4,0,6],[4,0,10],[6,0,6],[0,3,0,9],[0,2,0,6],[4,0,9],[0,2,0,3,0,8],[2,0,3,0,2],[0,6,0,3],[0,6,0,3,0],[0,7],[0,7,0],[0,3,0,10],[3,0,6],[0,8],[0,8,0],[0,6,0,4],[2,0,4],[10,0],[10]] (by decide) (by decide) (by decide) (by decide)
def e5_4_2 : Ext 5 groups5 s5_4 :=
  mkExt [0,1,3,2,4] s5_1 [[],[3,0,3],[0],[0,3,0,3],[0,7,0,6],[7,0,6],[9,0,4],[3,0,5,0,4],[0,5,0,8],[7,0,5],[0,3,0,5,0,3],[0,3,0,4],[0,9,0,4],[0,3,0,5,0,4],[5,0,8],[0,7,0,5],[3,0,5,0,3],[3,0,4],[5,0,7],[0,5,0,7],[0,9,0,3],[0,2],[9,0,3],[2],[7,0,7],[0,3,0],[0,7,0,7],[3,0],[0,3],[3],[5,0,3,0],[9,0,7],[5,0,3],[4],[0,9,0,8],[4,0],[0,5,0,3,0],[0,9,0,7],[0,5,0,3],[0,4],[9,0,8],[0,4,0],[0,5,0,4],[5,0,4],[0,5,0,4,0],[0,7,0,8],[5,0,4,0],[7,0,8],[0,3,0,5],[7,0,4],[0,3,0,5,0],[9,0,5,0],[0,5,0,10],[9,0,5],[3,0,9],[5],[0,9,0,10],[9,0,6],[5,0],[9,0,6,0],[0,7,0],[6,0],[0,7],[0,5,0,9],[6],[7,0,3],[0,8],[0,9,0,9],[0,8,0],[0,3,0,6,0],[3,0,10],[0,3,0,6],[3,0,5],[0,7,0,4],[3,0,5,0],[0,9,0,5,0],[5,0,10],[0,9,0,5],[0,3,0,9],[0,5],[9,0,10],[0,9,0,6],[0,5,0],[0,9,0,6,0],[7,0],[0,6,0],[7],[5,0,9],[0,6],[0,7,0,3],[8],[9,0,9],[8,0],[3,0,6,0],[0,3,0,10],[3,0,6],[9],[0,9],[9,0],[0,5,0,6],[0,9,0],[5,0,6],[7,0,10],[0,7,0,10],[7,0,10,0],[5,0,5],[0,7,0,10,0],[0,5,0,5],[0,3,0,7],[0,7,0,9,0],[3,0,8],[0,10,0],[0,7,0,9],[0,10],[3,0,7],[7,0,9,0],[0,3,0,8],[10,0],[7,0,9],[10]] (by decide) (by decide) (by decide) (by decide)
def e5_4_3 : Ext 5 groups5 s5_4 :=
  mkExt [0,1,3,4,2] s5_2 [[],[0],[0,0],[5,0,9],[0,2,0],[0,2],[2,0,2],[0,0,2],[5,0,10],[2,0,0],[2,0],[2],[0,3],[3,0],[3],[4,0,0],[4],[4,0],[2,0,8],[0,4,0],[0,4],[7,0,10],[0,0,4],[5,0,4],[0,9],[0,9,0],[7,0,4],[5],[2,0,6],[5,0],[6,0],[6,0,0],[6],[2,0,5],[0,0,7],[0,10],[0,0,9],[5,0,8],[2,0,9],[0,5],[0,5,0],[7,0,2],[7,0],[7],[0,0,10],[8],[8,0],[0,6],[9],[9,0],[2,0,3],[0,0,5],[5,0,5],[7,0,8],[0,8],[0,8,0],[0,0,6],[0,7,0],[0,7],[10]] (by decide) (by decide) (by decide) (by decide)
def e5_4_4 : Ext 5 groups5 s5_4 :=
  mkExt [0,1,4,2,3] s5_2 [[],[0,0],[0],[4,0,5],[2,0,2],[0,0,2],[0,2,0],[0,2],[4,0,6],[2,0],[2,0,0],[2],[3,0],[0,3],[3],[4,0],[4],[4,0,0],[5,0,4],[2,0,6],[0,0,4],[0,4,0],[0,4],[4,0,2],[0,0,9],[4,0,4],[2,0,9],[5],[5,0],[4,0,3],[0,8],[6,0],[6],[5,0,2],[0,7],[0,0,10],[0,9],[0,9,0],[5,0,6],[0,0,5],[5,0,5],[2,0,7],[0,10,0],[7],[0,10],[8],[4,0,8],[8,0],[9],[2,0,3],[9,0],[0,5],[0,5,0],[2,0,4],[0,0,8],[0,6,0],[0,6],[10,0],[0,0,7],[10]] (by decide) (by decide) (by decide) (by decide)
def e5_4_5 : Ext 5 groups5 s5_4 :=
  mkExt [0,1,4,3,2] s5_1 [[],[8,0,10],[6,0,7],[0,6,0,7],[0,8,0,10],[0],[4,0,5],[0,2,0],[0,4,0,6],[0,2],[0,4,0,6,0],[0,6,0,8],[8,0,9,0],[0,8,0,9,0],[2,0,2],[0,8,0,9],[0,2,0,2],[8,0,9],[2,0],[0,4,0,5],[4,0,6,0],[6,0,8],[4,0,6],[2],[0,3],[0,6,0,6],[0,8,0,8],[8,0,8],[6,0,6],[3],[0,2,0,5],[4,0],[2,0,6],[4],[2,0,6,0],[8,0,7],[0,6,0,5,0],[6,0,5,0],[0,4,0,2],[6,0,5],[4,0,2],[0,6,0,5],[0,4,0],[2,0,5],[0,2,0,6,0],[0,8,0,7],[0,2,0,6],[0,4],[0,6,0,10],[0,9],[0,4,0,7,0],[0,9,0],[0,4,0,7],[4,0,4],[8,0,6],[5],[2,0,7,0],[5,0],[2,0,7],[0,2,0,4],[0,10,0],[2,0,8],[6,0],[0,4,0,8],[6],[0,10],[6,0,2],[2,0,6,0,4],[0,8,0,4],[0,2,0,6,0,5],[8,0,5],[0,6,0,9],[8,0,2],[0,8,0,2],[0,2,0,9],[0,8,0,2,0],[2,0,9],[8,0,2,0],[0,6,0,4],[6,0,4],[4,0,9],[6,0,4,0],[0,4,0,9],[0,6,0,4,0],[0,8],[0,4,0,10],[7],[2,0,10],[7,0],[0,8,0],[8],[4,0,10],[0,7],[0,2,0,10],[0,7,0],[8,0],[9],[6,0,10],[4,0,7],[0,4,0,4],[4,0,7,0],[9,0],[0,5],[0,8,0,6],[0,2,0,7],[2,0,4],[0,2,0,7,0],[0,5,0],[0,6,0,2],[0,2,0,6,0,4],[8,0,4],[2,0,6,0,5],[0,8,0,5],[6,0,9],[10,0],[0,2,0,8],[0,6,0],[4,0,8],[0,6],[10]] (by decide) (by decide) (by decide) (by decide)
def e5_4_6 : Ext 5 groups5 s5_4 :=
  mkExt [0,2,1,3,4] s5_1 [[],[2,0,2],[4,0,9],[0,5,0,3],[3,0,5,0],[5,0,4],[0],[0,2,0,2],[0,4,0,9],[5,0,3],[0,3,0,5,0],[0,5,0,4],[0,3,0,6],[0,5,0,3,0],[3,0,6],[5,0,3,0],[0,2,0],[2,0],[3,0,5],[0,4,0,10],[0,3,0,5],[4,0,10],[0,2],[2],[5,0,5],[0,5,0],[2,0,4,0,8],[2,0,9],[4,0,2],[3],[0,2,0,8],[0,5],[3,0,2],[4],[0,3,0,9],[2,0,10],[0,2,0,4,0,3],[0,3,0,10],[0,4,0,5],[4,0],[0,6],[0,5,0,2],[0,4,0,6],[3,0],[0,3,0,9,0],[2,0,10,0],[0,6,0],[5,0,6],[0,5,0,5],[5,0],[0,2,0,4,0,8],[0,2,0,9],[0,4,0,2],[0,3],[2,0,8],[5],[0,3,0,2],[0,4],[3,0,9],[0,2,0,10],[2,0,4,0,3],[3,0,10],[4,0,5],[0,4,0],[6],[5,0,2],[4,0,6],[0,3,0],[3,0,9,0],[0,2,0,10,0],[6,0],[0,5,0,6],[2,0,3],[4,0,3,0],[0,2,0,3],[0,4,0,3,0],[8,0],[0,8,0],[0,5,0,9],[4,0,3],[0,7],[0,3,0,8],[0,4,0,4],[0,2,0,4,0],[5,0,9],[0,4,0,3],[7],[3,0,8],[4,0,4],[2,0,4,0],[8],[0,8],[5,0,10],[0,2,0,4],[0,5,0,10],[2,0,4],[9],[4,0,8],[0,9],[0,4,0,8],[0,3,0,4],[3,0,4],[9,0],[4,0,8,0],[0,2,0,6],[3,0,3],[0,5,0,8,0],[0,10,0],[0,9,0],[0,4,0,8,0],[2,0,6],[0,3,0,3],[5,0,8,0],[10,0],[2,0,5],[0,2,0,5],[0,5,0,8],[0,10],[5,0,8],[10]] (by decide) (by decide) (by decide) (by decide)
def e5_4_7 : Ext 5 groups5 s5_4 :=
  mkExt [0,2,1,4,3] s5_2 [[],[5,0,4],[9,0,5],[0],[3,0,6],[5,0,3],[7,0,9],[9,0,6],[0,2],[3,0,5],[7,0,10],[2],[0,5,0],[9,0,4],[3],[0,5],[4],[7,0,4],[7,0,3],[4,0],[0,6,0],[3,0],[9,0,3],[0,6],[5,0],[0,3],[3,0,7],[5],[7,0,5],[0,4],[0,3,0],[3,0,8],[6],[7,0,6],[0,4,0],[6,0],[9,0,7],[0,9],[8,0],[5,0,7],[7,0],[0,10,0],[0,9,0],[7],[9,0,8],[8],[0,10],[5,0,8],[9],[3,0,4],[0,8,0],[9,0],[0,7],[3,0,3],[5,0,9],[0,7,0],[10,0],[0,8],[5,0,10],[10]] (by decide) (by decide) (by decide) (by decide)
def e5_4_8 : Ext 5 groups5 s5_4 :=
  mkExt [0,2,3,1,4] s5_2 [[],[0,2,0],[2,0,2],[3,0,8],[0],[2,0,0],[0,0],[2,0],[3,0,7],[0,2],[0,0,2],[2],[0,8,0],[2,0,9],[3],[0,7,0],[4],[0,0,6],[0,0,5],[0,7],[4,0],[0,8],[2,0,10],[3,0],[4,0,8],[3,0,10],[0,3],[5],[0,0,7],[0,4,0],[2,0,5],[0,4],[6],[6,0],[0,3,0],[4,0,7],[8,0],[3,0,6],[0,0,3],[7,0],[0,0,4],[0,6],[0,5],[7],[2,0,4],[8],[3,0,5],[4,0,4],[9],[0,9],[0,0,9],[2,0,8],[9,0],[0,10],[4,0,6],[10,0],[0,9,0],[3,0,4],[4,0,5],[10]] (by decide) (by decide) (by decide) (by decide)
def e5_4_10 : Ext 5 groups5 s5_4 :=
  mkExt [0,2,4,1,3] s5_3 [[],[0],[0,2],[2],[3],[4],[0,8],[0,7],[0,3],[5],[6],[0,4],[0,9],[0,10],[7],[8],[9],[0,6],[0,5],[10]] (by decide) (by decide) (by decide) (by decide)
def e5_4_12 : Ext 5 groups5 s5_4 :=
  mkExt [0,3,1,2,4] s5_2 [[],[2,0,2],[0,2,0],[6,0,3],[0,0],[2,0],[0],[2,0,0],[6,0,4],[0,0,2],[0,2],[2],[0,6,0],[4,0,2],[3],[6,0,9],[4],[0,6],[0,5],[0,0,7],[2,0,10],[0,0,8],[4,0],[0,5,0],[0,7,0],[6,0],[0,0,3],[5],[0,7],[6,0,2],[4,0,6],[0,0,4],[6],[0,8],[5,0],[2,0,4],[4,0,8],[7,0],[0,3],[2,0,8],[0,4],[8,0],[0,0,5],[7],[4,0,7],[8],[0,4,0],[2,0,7],[9],[0,0,9],[0,9],[0,9,0],[6,0,8],[10,0],[9,0],[0,10],[4,0,4],[6,0,7],[2,0,6],[10]] (by decide) (by decide) (by decide) (by decide)
def e5_4_14 : Ext 5 groups5 s5_4 :=
  mkExt [0,3,2,1,4] s5_1 [[],[7,0,4],[5,0,6],[3,0,7,0],[0,7,0,3],[2,0,2],[3,0,8],[0,2,0],[0,3,0,8],[2,0],[0,7,0,3,0],[7,0,3,0],[0,5,0,6],[0,3,0,7,0],[0],[0,7,0,4],[0,2,0,2],[7,0,3],[0,2],[0,3,0,7],[0,5,0,5],[5,0,5],[3,0,7],[2],[2,0,9],[2,0,5,0,4],[0,7,0],[7,0,5],[5,0,7],[3],[0,2,0,5],[3,0,2],[0,7],[4],[0,5,0,9],[7,0,6],[0,2,0,5,0],[0,8,0],[0,3,0,3],[5,0,8],[3,0],[7,0,6,0],[0,3,0,4],[0,8],[0,2,0,5,0,2],[0,7,0,2],[0,2,0,6],[4,0],[5,0,2,0],[2,0,3],[0,5,0,2,0],[0,2,0,3],[0,6,0],[6,0],[7,0,7],[5],[0,5,0,2],[3,0,9],[0,6],[0,2,0,4],[0,7,0,7],[0,5],[5,0,2],[0,3,0,9],[6],[2,0,4],[5,0],[0,5,0],[0,7,0,8],[0,3,0,9,0],[7,0,8],[3,0,9,0],[7,0],[0,7,0,5],[0,2,0,9],[0,2,0,5,0,4],[0,3],[0,5,0,7],[2,0,5,0],[8,0],[3,0,3],[0,5,0,8],[0,3,0],[0,7,0,6,0],[2,0,5],[0,3,0,2],[7],[0,4],[5,0,9],[0,7,0,6],[8],[3,0,4],[2,0,6],[0,4,0],[2,0,5,0,2],[7,0,2],[9],[5,0,4],[3,0,6],[0,3,0,6],[0,5,0,4],[0,9],[2,0,8],[0,7,0,9],[0,2,0,7],[0,10],[0,5,0,4,0],[0,3,0,5],[2,0,8,0],[0,2,0,8,0],[9,0],[0,5,0,3],[0,9,0],[5,0,3],[7,0,9],[0,2,0,8],[5,0,4,0],[3,0,5],[2,0,7],[10]] (by decide) (by decide) (by decide) (by decide)
def es5_4 : List (Ext 5 groups5 s5_4) := [e5_4_1,e5_4_2,e5_4_3,e5_4_4,e5_4_5,e5_4_6,e5_4_7,e5_4_8,e5_4_10,e5_4_12,e5_4_14]
theorem cover5_4 : List.Perm U5 (s5_4 ++ es5_4.flatMap (fun e => coset s5_4 e.g)) := by decide
theorem step5 (H : Subgroup (Equiv.Perm (Fin 5))) :
  ∀ S ∈ groups5, Includes H S → ∀ p ∈ H, code p ∉ S →
    ∃ T ∈ groups5, S.length < T.length ∧ Includes H T := by
  intro S hs hS p hp hn
  simp only [groups5, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact extend es5_0 cover5_0 fullU5 H hS p hp hn
  · exact extend es5_1 cover5_1 fullU5 H hS p hp hn
  · exact extend es5_2 cover5_2 fullU5 H hS p hp hn
  · exact extend es5_3 cover5_3 fullU5 H hS p hp hn
  · exact extend es5_4 cover5_4 fullU5 H hS p hp hn
theorem valid5_0 : ∀ c ∈ s5_0, valid 5 c := by decide
theorem valid5_1 : ∀ c ∈ s5_1, valid 5 c := by decide
theorem valid5_2 : ∀ c ∈ s5_2, valid 5 c := by decide
theorem valid5_3 : ∀ c ∈ s5_3, valid 5 c := by decide
theorem valid5_4 : ∀ c ∈ s5_4, valid 5 c := by decide
def gen5_0 : List Code := [[1,2,3,4,0]]
def k5_0 : Subgroup (Equiv.Perm (Fin 5)) := subgroup 5 gen5_0
theorem match5_0 : Matches k5_0 s5_0 :=
  subgroup_matches gen5_0 s5_0 [[],[0],[0,0],[0,0,0],[0,0,0,0]] (by decide) (by decide) (by decide) (by decide)
def t5_0 : T 5 := ⟨k5_0,(trans_iff (by decide) match5_0 valid5_0).mpr (by decide)⟩
theorem card5_0 : Nat.card k5_0 = 5 := matches_card match5_0 valid5_0 (by decide)
def k5_1 : Subgroup (Equiv.Perm (Fin 5)) := ⊤
theorem match5_1 : Matches k5_1 s5_1 := by
  intro p
  exact ⟨fun _ => fullU5 p,fun _ => trivial⟩
def t5_1 : T 5 := ⟨k5_1,(trans_iff (by decide) match5_1 valid5_1).mpr (by decide)⟩
theorem card5_1 : Nat.card k5_1 = 120 := matches_card match5_1 valid5_1 (by decide)
def gen5_2 : List Code := [[0,1,3,4,2],[0,2,1,4,3],[1,0,2,4,3]]
def k5_2 : Subgroup (Equiv.Perm (Fin 5)) := subgroup 5 gen5_2
theorem match5_2 : Matches k5_2 s5_2 :=
  subgroup_matches gen5_2 s5_2 [[],[0],[0,0],[1],[1,0,0],[1,0],[0,1],[0,1,0],[0,1,0,0],[0,0,1],[1,0,1],[0,0,1,0],[2],[0,2],[2,0],[2,1],[2,1,0],[2,1,0,0],[0,2,1],[2,1,0,1],[0,2,1,0],[2,0,1],[2,0,1,0],[0,2,1,0,1],[1,2],[1,2,0],[1,0,2],[1,2,1],[2,1,0,2],[1,2,1,0],[1,2,0,1],[1,2,0,1,0],[1,0,2,1,0,1],[1,0,2,1],[1,2,1,0,1],[1,0,2,1,0],[0,1,2],[0,1,0,2],[0,1,2,0],[0,1,2,1],[0,1,2,1,0],[0,2,1,0,2],[0,1,0,2,1],[0,1,2,1,0,1],[0,1,0,2,1,0],[0,1,2,0,1],[0,1,2,0,1,0],[0,1,0,2,1,0,1],[0,0,1,2],[1,0,1,2],[0,0,1,0,2],[2,0,1,2],[2,0,1,0,2],[2,0,1,2,0],[1,0,1,2,1],[1,0,1,2,1,0],[1,0,2,1,0,2],[0,0,1,0,2,1],[2,0,1,2,0,1],[0,0,1,0,2,1,0]] (by decide) (by decide) (by decide) (by decide)
def t5_2 : T 5 := ⟨k5_2,(trans_iff (by decide) match5_2 valid5_2).mpr (by decide)⟩
theorem card5_2 : Nat.card k5_2 = 60 := matches_card match5_2 valid5_2 (by decide)
def gen5_3 : List Code := [[0,2,4,1,3],[1,0,4,3,2]]
def k5_3 : Subgroup (Equiv.Perm (Fin 5)) := subgroup 5 gen5_3
theorem match5_3 : Matches k5_3 s5_3 :=
  subgroup_matches gen5_3 s5_3 [[],[0],[0,0,0],[0,0],[1],[1,0,0],[1,0,0,0],[1,0],[0,1],[1,0,0,1],[0,1,0],[0,1,0,0],[0,0,0,1],[0,1,0,1,0],[0,1,0,1],[1,0,1,0,1],[0,0,1],[1,0,1],[0,1,0,0,1],[1,0,1,0]] (by decide) (by decide) (by decide) (by decide)
def t5_3 : T 5 := ⟨k5_3,(trans_iff (by decide) match5_3 valid5_3).mpr (by decide)⟩
theorem card5_3 : Nat.card k5_3 = 20 := matches_card match5_3 valid5_3 (by decide)
def gen5_4 : List Code := [[0,4,3,2,1],[1,0,4,3,2]]
def k5_4 : Subgroup (Equiv.Perm (Fin 5)) := subgroup 5 gen5_4
theorem match5_4 : Matches k5_4 s5_4 :=
  subgroup_matches gen5_4 s5_4 [[],[0],[1],[1,0],[1,0,1],[1,0,1,0],[0,1,0,1,0],[0,1,0,1],[0,1],[0,1,0]] (by decide) (by decide) (by decide) (by decide)
def t5_4 : T 5 := ⟨k5_4,(trans_iff (by decide) match5_4 valid5_4).mpr (by decide)⟩
theorem card5_4 : Nat.card k5_4 = 10 := matches_card match5_4 valid5_4 (by decide)
def reps5 : Fin 5 → T 5 := ![t5_0,t5_1,t5_2,t5_3,t5_4]
end OMA.AuxStep
namespace OMA.AuxStep
open OMA.S_oeis_a002106

def cpow (n : ℕ) (c : Code) : ℕ → Code
  | 0 => code (1 : Equiv.Perm (Fin n))
  | k+1 => comp (cpow n c k) c

theorem code_pow {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) :
    code (p^k) = cpow n (code p) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,code_mul,ih,cpow]

theorem conjugate_element {n : ℕ} (p : Equiv.Perm (Fin n)) (g gi c : Code)
    (hg : valid n g) (hgi : valid n gi) (hi : comp g gi = code (1 : Equiv.Perm (Fin n)))
    (hc : comp (comp g (code p)) gi = c) : ∃ z : Equiv.Perm (Fin n), code ((MulAut.conj z) p) = c := by
  obtain ⟨z,hz⟩ := exists_code hg
  obtain ⟨zi,hzi⟩ := exists_code hgi
  have he : z*zi=1 := code_inj (by rw [code_mul,hz,hzi,hi])
  have hinv : z⁻¹=zi := by rw [← mul_one z⁻¹,← he,inv_mul_cancel_left]
  exact ⟨z,by simpa [MulAut.conj_apply,code_mul,hz,hinv,hzi] using hc⟩

theorem five_cycle (H : T 5) : ∃ p ∈ H.1, p ^ 5 = 1 ∧ p ≠ 1 := by
  classical
  have ho : MulAction.orbit H.1 (0 : Fin 5) = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    obtain ⟨g,hg,he⟩ := H.2 0 y
    exact ⟨⟨g,hg⟩,he⟩
  have hc : Fintype.card (MulAction.orbit H.1 (0 : Fin 5)) = 5 := by
    have e : MulAction.orbit H.1 (0 : Fin 5) ≃ Fin 5 :=
      (Equiv.subtypeEquivRight (fun y => show y ∈ MulAction.orbit H.1 (0 : Fin 5) ↔ y ∈ (Set.univ : Set (Fin 5)) by rw [ho])).trans (Equiv.Set.univ _)
    exact (Fintype.card_congr e).trans (Fintype.card_fin 5)
  have hd : 5 ∣ Fintype.card H.1 := ⟨_,by
    rw [← MulAction.card_orbit_mul_card_stabilizer_eq_card_group H.1 (0 : Fin 5),hc]⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card 5 hd
  have hp := pow_orderOf_eq_one x
  rw [hx] at hp
  refine ⟨x.1,x.2,?_,?_⟩
  · simpa only [Subgroup.coe_pow,Subgroup.coe_one] using congrArg (fun z : H.1 => z.val) hp
  · intro he
    have hx1 : x = 1 := Subtype.ext he
    rw [hx1,orderOf_one] at hx
    contradiction

def cycles5 : List Code := [[1,2,3,4,0],[1,2,4,0,3],[1,3,0,4,2],[1,3,4,2,0],[1,4,0,2,3],[1,4,3,0,2],[2,0,3,4,1],[2,0,4,1,3],[2,3,1,4,0],[2,3,4,0,1],[2,4,1,0,3],[2,4,3,1,0],[3,0,1,4,2],[3,0,4,2,1],[3,2,0,4,1],[3,2,4,1,0],[3,4,0,1,2],[3,4,1,2,0],[4,0,1,2,3],[4,0,3,1,2],[4,2,0,1,3],[4,2,3,0,1],[4,3,0,2,1],[4,3,1,0,2]]
theorem cycle_filter : U5.filter (fun c => decide (cpow 5 c 5 = code (1 : Equiv.Perm (Fin 5)) ∧ c ≠ code (1 : Equiv.Perm (Fin 5)))) = cycles5 := by decide
theorem conjugate_cycle (p : Equiv.Perm (Fin 5)) (hp : p^5=1) (hn : p≠1) :
    ∃ z : Equiv.Perm (Fin 5), code ((MulAut.conj z) p) = [1,2,3,4,0] := by
  have hc : code p ∈ cycles5 := by
    rw [← cycle_filter]
    apply List.mem_filter.mpr
    refine ⟨fullU5 p,decide_eq_true ⟨?_,fun h => hn (code_inj h)⟩⟩
    rw [← code_pow,hp]
  simp only [cycles5,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc | hc
  · exact conjugate_element p [0,1,2,3,4] [0,1,2,3,4] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,1,2,4,3] [0,1,2,4,3] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,1,4,2,3] [0,1,3,4,2] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,1,3,2,4] [0,1,3,2,4] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,1,4,3,2] [0,1,4,3,2] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,1,3,4,2] [0,1,4,2,3] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,4,1,2,3] [0,2,3,4,1] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,4,1,3,2] [0,2,4,3,1] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,2,1,3,4] [0,2,1,3,4] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,3,1,4,2] [0,2,4,1,3] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,2,1,4,3] [0,2,1,4,3] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,3,1,2,4] [0,2,3,1,4] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,4,3,1,2] [0,3,4,2,1] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,4,2,1,3] [0,3,2,4,1] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,3,4,1,2] [0,3,4,1,2] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,2,3,1,4] [0,3,1,2,4] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,2,4,1,3] [0,3,1,4,2] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,3,2,1,4] [0,3,2,1,4] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,4,3,2,1] [0,4,3,2,1] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,4,2,3,1] [0,4,2,3,1] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,3,4,2,1] [0,4,3,1,2] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,2,3,4,1] [0,4,1,2,3] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,2,4,3,1] [0,4,1,3,2] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
  · exact conjugate_element p [0,3,2,4,1] [0,4,2,1,3] [1,2,3,4,0] (by decide) (by decide) (by decide) (by rw [hc]; decide)
theorem reps5cover (H : T 5) : ∃ i : Fin 5, conjRel 5 H (reps5 i) := by
  obtain ⟨p,hp,hpow,hne⟩ := five_cycle H
  obtain ⟨z,hz⟩ := conjugate_cycle p hpow hne
  let K : Subgroup (Equiv.Perm (Fin 5)) := Subgroup.map (MulAut.conj z) H.1
  have hstart : Includes K [[1,2,3,4,0]] := by
    intro c hc
    have he : c = [1,2,3,4,0] := by simpa using hc
    exact ⟨(MulAut.conj z) p,Subgroup.mem_map.mpr ⟨p,hp,rfl⟩,hz.trans he.symm⟩
  have hw : words 5 [[1,2,3,4,0]] [[],[0],[0,0],[0,0,0],[0,0,0,0]] = s5_0 := by decide
  have hS : Includes K s5_0 := hw ▸ words_mem hstart _
  obtain ⟨S,hs,hM⟩ := classify (H := K) (groups := groups5) ⟨s5_0,by decide,hS⟩ (step5 K)
  simp only [groups5,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,z,Subgroup.ext fun p => (hM p).trans (match5_0 p).symm⟩
  · exact ⟨1,z,Subgroup.ext fun p => (hM p).trans (match5_1 p).symm⟩
  · exact ⟨2,z,Subgroup.ext fun p => (hM p).trans (match5_2 p).symm⟩
  · exact ⟨3,z,Subgroup.ext fun p => (hM p).trans (match5_3 p).symm⟩
  · exact ⟨4,z,Subgroup.ext fun p => (hM p).trans (match5_4 p).symm⟩

theorem card_conj {n : ℕ} {p q : T n} (h : conjRel n p q) :
    Nat.card p.1 = Nat.card q.1 := by
  obtain ⟨g,hg⟩ := h
  rw [← hg]
  exact (Subgroup.card_map_of_injective (MulAut.conj g).injective).symm

def allSq {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ p ∈ H, p*p = 1

theorem square_conj {n : ℕ} {p q : T n} (h : conjRel n p q) :
    allSq p.1 ↔ allSq q.1 := by
  obtain ⟨g,hg⟩ := h
  rw [← hg]
  constructor
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := Subgroup.mem_map.mp hy
    rw [← map_mul,h x hx,map_one]
  · intro h x hx
    apply (MulAut.conj g).injective
    rw [map_mul,map_one]
    exact h _ (Subgroup.mem_map.mpr ⟨x,hx,rfl⟩)

theorem sq_iff {n : ℕ} {H : Subgroup (Equiv.Perm (Fin n))} {S : List Code}
    (hm : Matches H S) (hv : ∀ c ∈ S, valid n c) :
    allSq H ↔ ∀ c ∈ S, comp c c = code (1 : Equiv.Perm (Fin n)) := by
  constructor
  · intro h c hc
    obtain ⟨p,hp⟩ := exists_code (hv c hc)
    rw [← hp, ← code_mul,h p ((hm p).mpr (hp ▸ hc))]
  · intro h p hp
    exact code_inj (by rw [code_mul]; exact h _ ((hm p).mp hp))

theorem four_sq : allSq k4_29 := (sq_iff match4_29 valid4_29).mpr (by decide)
theorem four_nsq : ¬ allSq k4_8 := fun h => (by decide : ¬ ∀ c ∈ s4_8, comp c c = code (1 : Equiv.Perm (Fin 4))) ((sq_iff match4_8 valid4_8).mp h)

theorem reps4card (i : Fin 5) : Nat.card (reps4 i).1 = (![4,4,8,12,24] : Fin 5 → ℕ) i := by
  fin_cases i
  · exact card4_8
  · exact card4_29
  · exact card4_21
  · exact card4_25
  · exact card4_19

theorem reps5card (i : Fin 5) : Nat.card (reps5 i).1 = (![5,120,60,20,10] : Fin 5 → ℕ) i := by
  fin_cases i
  · exact card5_0
  · exact card5_1
  · exact card5_2
  · exact card5_3
  · exact card5_4

theorem reps4distinct (i j : Fin 5) (h : conjRel 4 (reps4 i) (reps4 j)) : i=j := by
  have hc := card_conj h
  rw [reps4card,reps4card] at hc
  have he : i=j ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) := by
    have hf : ∀ i j : Fin 5, (![4,4,8,12,24] : Fin 5 → ℕ) i = (![4,4,8,12,24] : Fin 5 → ℕ) j →
      i=j ∨ (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) := by decide
    exact hf i j hc
  rcases he with he | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact he
  · exact (four_nsq ((square_conj h).mpr four_sq)).elim
  · exact (four_nsq ((square_conj h).mp four_sq)).elim

theorem reps5distinct (i j : Fin 5) (h : conjRel 5 (reps5 i) (reps5 j)) : i=j := by
  have hc := card_conj h
  rw [reps5card,reps5card] at hc
  exact (by decide : Function.Injective (![5,120,60,20,10] : Fin 5 → ℕ)) hc

theorem count_reps {n : ℕ} (reps : Fin 5 → T n)
    (hcover : ∀ p : T n, ∃ i, conjRel n p (reps i))
    (hdist : ∀ i j : Fin 5, conjRel n (reps i) (reps j) → i=j) : a n = 5 := by
  classical
  let f : Fin 5 → Quotient (conjSetoid n) := fun i => Quotient.mk (conjSetoid n) (reps i)
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact hdist i j (Quotient.exact h)
    · intro q
      refine Quotient.inductionOn q fun p => ?_
      obtain ⟨i,hi⟩ := hcover p
      exact ⟨i,(Quotient.sound (s := conjSetoid n) hi).symm⟩
  unfold a
  exact (Fintype.card_congr (Equiv.ofBijective f hf)).symm.trans (Fintype.card_fin 5)

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a002106_R1.H1 := by
  exact ⟨OMA.AuxStep.count_reps OMA.AuxStep.reps4 OMA.AuxStep.reps4cover OMA.AuxStep.reps4distinct,
    OMA.AuxStep.count_reps OMA.AuxStep.reps5 OMA.AuxStep.reps5cover OMA.AuxStep.reps5distinct⟩
