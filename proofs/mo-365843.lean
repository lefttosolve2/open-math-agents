import OMAStatements.S_mo_365843
import Mathlib

-- Problem: mo-365843
-- Upstream: https://mathoverflow.net/questions/365843
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_365843

open OMA.S_mo_365843
open Finset

theorem count_eq (n : Nat) (P : Fin n → Bool) :
    countFin n P = (univ.filter fun v => P v = true).card := by
  induction n with
  | zero => simp [countFin]
  | succ n ih =>
    rw [countFin, ih, Finset.card_filter, Finset.card_filter]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    simp [Fin.castSucc, Fin.last, Nat.add_comm]; rfl

theorem any_eq (n : Nat) (P : Fin n → Bool) :
    anyFin n P = true ↔ ∃ v, P v = true := by
  induction n with
  | zero => simp [anyFin]
  | succ n ih =>
    rw [anyFin, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨v, hv⟩)
      · exact ⟨Fin.last n, h⟩
      · exact ⟨v.castSucc, hv⟩
    · rintro ⟨v,hv⟩
      refine Fin.lastCases ?_ ?_ v hv
      · exact Or.inl
      · intro i hi
        exact Or.inr ⟨i,hi⟩

variable {n : Nat}

def N (G : SimpleGraph n) (v : Fin n) : Finset (Fin n) :=
  univ.filter fun w => w = v ∨ G.adj v w = true

def C (G : SimpleGraph n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.biUnion (N G)

theorem mem_N {G : SimpleGraph n} {v w : Fin n} :
    w ∈ N G v ↔ w = v ∨ G.adj v w = true := by simp [N]

theorem N_symm (G : SimpleGraph n) (v w : Fin n) :
    w ∈ N G v ↔ v ∈ N G w := by
  rw [mem_N, mem_N, G.symm v w, eq_comm]

theorem card_N (G : SimpleGraph n) (v : Fin n) :
    (N G v).card = deg G v + 1 := by
  rw [deg, count_eq]
  have h : N G v = insert v (univ.filter fun w => G.adj v w = true) := by
    ext w
    simp [N]
  rw [h, Finset.card_insert_of_notMem]
  simp [G.loopless]

theorem mem_C {G : SimpleGraph n} {S : Finset (Fin n)} {v : Fin n} :
    v ∈ C G S ↔ ∃ w ∈ S, v ∈ N G w := Finset.mem_biUnion

theorem C_mono (G : SimpleGraph n) {S T : Finset (Fin n)} (h : S ⊆ T) :
    C G S ⊆ C G T := by
  intro v hv
  obtain ⟨w, hw, hvw⟩ := mem_C.mp hv
  exact mem_C.mpr ⟨w, h hw, hvw⟩

theorem sub_C (G : SimpleGraph n) (S : Finset (Fin n)) : S ⊆ C G S :=
  fun v hv => mem_C.mpr ⟨v,hv,mem_N.mpr (Or.inl rfl)⟩

def B (S : Finset (Fin n)) (v : Fin n) : Bool := decide (v ∈ S)

theorem B_eq {S : Finset (Fin n)} {v : Fin n} : B S v = true ↔ v ∈ S := by simp [B]

def Conn (G : SimpleGraph n) (S : Finset (Fin n)) : Prop :=
  IsConnectedSubset G (B S)

theorem reach_mono {G H : SimpleGraph n} {S T : Fin n → Bool}
    (hs : ∀ v, S v = true → T v = true)
    (hg : ∀ v w, G.adj v w = true → H.adj v w = true)
    {v w : Fin n} (h : IndReach G S v w) : IndReach H T v w := by
  induction h with
  | refl hv => exact .refl (hs _ hv)
  | step _ hw he ih => exact .step ih (hs _ hw) (hg _ _ he)

theorem reach_trans {G : SimpleGraph n} {S : Fin n → Bool}
    {u v w : Fin n} (h : IndReach G S u v) (h' : IndReach G S v w) :
    IndReach G S u w := by
  induction h' with
  | refl => exact h
  | step _ hw he ih => exact .step ih hw he

theorem conn_single (G : SimpleGraph n) (v : Fin n) : Conn G {v} := by
  refine ⟨⟨v,B_eq.mpr (by simp)⟩, ?_⟩
  intro u w hu hw
  have hu' : u = v := by simpa using B_eq.mp hu
  have hw' : w = v := by simpa using B_eq.mp hw
  subst u; subst w
  exact .refl hu

theorem conn_insert {G : SimpleGraph n} {S : Finset (Fin n)}
    {x : Fin n} (hS : Conn G S) (hx : x ∈ C G S) :
    Conn G (insert x S) := by
  by_cases hxS : x ∈ S
  · simpa [Finset.insert_eq_of_mem hxS] using hS
  obtain ⟨y,hy,hxy⟩ := mem_C.mp hx
  have e : G.adj y x = true := by
    rcases mem_N.mp hxy with h | h
    · exact False.elim (hxS (h ▸ hy))
    · exact h
  have hs : ∀ v, B S v = true → B (insert x S) v = true :=
    fun v hv => B_eq.mpr (Finset.mem_insert_of_mem (B_eq.mp hv))
  have h_old : ∀ u v, u ∈ S → v ∈ S → IndReach G (B (insert x S)) u v :=
    fun u v hu hv => reach_mono hs (fun _ _ h => h) (hS.2 u v (B_eq.mpr hu) (B_eq.mpr hv))
  have hx' : B (insert x S) x = true := B_eq.mpr (by simp)
  have hy' := hs y (B_eq.mpr hy)
  have hxy' : IndReach G (B (insert x S)) x y := .step (.refl hx') hy' (by rwa [G.symm])
  refine ⟨⟨x,hx'⟩, ?_⟩
  intro u v hu hv
  rcases Finset.mem_insert.mp (B_eq.mp hu) with rfl | huS
  · rcases Finset.mem_insert.mp (B_eq.mp hv) with rfl | hv
    · exact .refl hx'
    · exact reach_trans hxy' (h_old y v hy hv)
  · rcases Finset.mem_insert.mp (B_eq.mp hv) with rfl | hv
    · exact .step (h_old u y huS hy) hx' e
    · exact h_old u v huS hv

theorem extend_three {G : SimpleGraph n} {S : Finset (Fin n)} {v : Fin n}
    (hS : Conn G S) (hv : v ∈ C G (C G (C G S))) :
    ∃ T : Finset (Fin n), Conn G T ∧ S ⊆ T ∧ v ∈ T ∧ T.card ≤ S.card + 3 := by
  obtain ⟨y,hy,hyv⟩ := mem_C.mp hv
  obtain ⟨x,hx,hxy⟩ := mem_C.mp hy
  let U := insert x S
  have hU : Conn G U := conn_insert hS hx
  have hyU : y ∈ C G U := mem_C.mpr ⟨x,by simp [U],hxy⟩
  let W := insert y U
  have hW : Conn G W := conn_insert hU hyU
  have hvW : v ∈ C G W := mem_C.mpr ⟨y,by simp [W],hyv⟩
  refine ⟨insert v W, conn_insert hW hvW, ?_, by simp, ?_⟩
  · exact (Finset.subset_insert x S).trans ((Finset.subset_insert y U).trans (Finset.subset_insert v W))
  · have h1 := Finset.card_insert_le x S
    have h2 := Finset.card_insert_le y U
    have h3 := Finset.card_insert_le v W
    dsimp [W,U] at *
    omega

end OMA.Aux_mo_365843

namespace OMA.Aux_mo_365843

open OMA.S_mo_365843
open Finset

variable {n : Nat}

theorem some_outside_edge (G : SimpleGraph n) (hc : IsConnected G)
    (E : Finset (Fin n)) (hE : E.Nonempty) (h : E ≠ univ) :
    ∃ v ∈ C G E, v ∉ E := by
  classical
  by_contra hn
  have hclosed : C G E ⊆ E := by
    intro v hv
    by_contra hv'
    exact hn ⟨v,hv,hv'⟩
  obtain ⟨x,hx⟩ := hE
  have all : ∀ y : Fin n, y ∈ E := by
    intro y
    have hy := hc x y
    induction hy with
    | refl => exact hx
    | step _ _ he ih =>
      exact hclosed (mem_C.mpr ⟨_,ih,mem_N.mpr (Or.inr he)⟩)
  exact h (Finset.eq_univ_of_forall all)

theorem find_set (G : SimpleGraph n) (hn : 0 < n) (hc : IsConnected G)
    (k : Nat) (hk : 0 < k)
    (hd : ∀ v, (3*k)*(3*k) ≤ (N G v).card) :
    ∃ S : Finset (Fin n), Conn G S ∧ k * S.card ≤ n ∧
      (3*k) * (univ \ C G S).card ≤ n := by
  classical
  let F := (univ : Finset (Finset (Fin n))).filter
    (fun S => Conn G S ∧ k * S.card ≤ (C G S).card)
  have hF : F.Nonempty := by
    let x : Fin n := ⟨0,hn⟩
    refine ⟨{x}, ?_⟩
    simp only [F, mem_filter, mem_univ, true_and, card_singleton, Nat.mul_one]
    refine ⟨conn_single G x, ?_⟩
    have hN : N G x ⊆ C G {x} := fun v hv => mem_C.mpr ⟨x,by simp,hv⟩
    have hcard := Finset.card_le_card hN
    have hh := hd x
    nlinarith
  obtain ⟨S,hSF,hmax⟩ := Finset.exists_max_image F Finset.card hF
  have hS : Conn G S ∧ k * S.card ≤ (C G S).card := by
    simpa [F] using hSF
  have hmax' : ∀ T : Finset (Fin n), Conn G T → k * T.card ≤ (C G T).card →
      T.card ≤ S.card := fun T hT ht => hmax T (by simp [F,hT,ht])
  have hsmall : ∀ v ∈ C G (C G (C G S)), (N G v \ C G S).card < 3*k := by
    intro v hv
    by_contra! hlarge
    obtain ⟨T,hT,hST,hvT,hcard⟩ := extend_three hS.1 hv
    have hcc := C_mono G hST
    have hnew : N G v \ C G S ⊆ C G T \ C G S := by
      intro w hw
      rw [mem_sdiff] at hw ⊢
      exact ⟨mem_C.mpr ⟨v,hvT,hw.1⟩,hw.2⟩
    have hnewcard := Finset.card_le_card hnew
    have hdiff := Finset.card_sdiff_add_card_eq_card hcc
    have hkt : k * T.card ≤ (C G T).card := by
      have hm := Nat.mul_le_mul_left k hcard
      rw [Nat.mul_add] at hm
      omega
    have hle := hmax' T hT hkt
    have heq := Finset.eq_of_subset_of_card_le hST hle
    subst T
    have : N G v \ C G S = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr
      (fun w hw => mem_C.mpr ⟨v,hvT,hw⟩)
    simp [this] at hlarge
    omega
  have hE : C G (C G S) = univ := by
    by_contra he
    have hne : (C G (C G S)).Nonempty := by
      obtain ⟨v,hv⟩ := hS.1.1
      exact ⟨v,sub_C G _ (sub_C G _ (B_eq.mp hv))⟩
    obtain ⟨v,hv,hvo⟩ := some_outside_edge G hc _ hne he
    have hnsub : N G v \ C G S = N G v := by
      ext w
      simp only [mem_sdiff, and_iff_left_iff_imp]
      intro hw hwc
      exact hvo (mem_C.mpr ⟨w,hwc,(N_symm G _ _).mp hw⟩)
    have hs := hsmall v hv
    rw [hnsub] at hs
    have hh := hd v
    nlinarith
  have hsall : ∀ v : Fin n, (N G v \ C G S).card ≤ 3*k := by
    intro v
    exact Nat.le_of_lt (hsmall v (sub_C G _ (by rw [hE]; exact mem_univ _)))
  refine ⟨S,hS.1, hS.2.trans ?_, ?_⟩
  · simpa using (Finset.card_le_card (Finset.subset_univ (C G S)))
  let U := univ \ C G S
  let r := fun v w : Fin n => w ∈ N G v
  have hcount := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := univ) (t := U) r
  have habove : ∀ v : Fin n, Finset.bipartiteAbove r U v = N G v \ C G S := by
    intro v
    ext w
    simp [Finset.bipartiteAbove, r,U, and_comm]
  have hbelow : ∀ w : Fin n, Finset.bipartiteBelow r univ w = N G w := by
    intro w
    ext v
    simp [Finset.bipartiteBelow,r,N_symm G v w]
  simp only [habove,hbelow] at hcount
  have hupper : (∑ v : Fin n, (N G v \ C G S).card) ≤ n*(3*k) := by
    calc
      _ ≤ ∑ _v : Fin n, (3*k) := Finset.sum_le_sum (fun v _ => hsall v)
      _ = _ := by simp
  have hlower : U.card * ((3*k)*(3*k)) ≤ ∑ w ∈ U, (N G w).card := by
    calc
      _ = ∑ _w ∈ U, ((3*k)*(3*k)) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun w _ => hd w)
  have htotal := hlower.trans (hcount ▸ hupper)
  apply Nat.le_of_mul_le_mul_right (c := 3*k)
  · simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using htotal
  · omega

end OMA.Aux_mo_365843

namespace OMA.Aux_mo_365843

open OMA.S_mo_365843
open Finset

variable {n : Nat}

theorem boundary_iff (G : SimpleGraph n) (S : Finset (Fin n)) (v : Fin n) :
    boundary G (B S) v = true ↔ v ∉ S ∧ v ∈ C G S := by
  simp only [boundary, Bool.and_eq_true, Bool.not_eq_true', B, decide_eq_false_iff_not,
    any_eq, decide_eq_true_eq, mem_C, mem_N]
  constructor
  · rintro ⟨hv,w,hw,he⟩
    exact ⟨hv,w,hw,Or.inr (by rwa [G.symm])⟩
  · rintro ⟨hv,w,hw,he | he⟩
    · exact False.elim (hv (he ▸ hw))
    · exact ⟨hv,w,hw,by rwa [G.symm]⟩

theorem inter_sub (G H : SimpleGraph n) (S : Finset (Fin n)) :
    C (graphInter G H) S ⊆ C G S := by
  intro v hv
  obtain ⟨w,hw,he⟩ := mem_C.mp hv
  refine mem_C.mpr ⟨w,hw,mem_N.mpr ?_⟩
  rcases mem_N.mp he with h | h
  · exact Or.inl h
  · change (G.adj w v && H.adj w v) = true at h
    simp only [Bool.and_eq_true] at h
    exact Or.inr h.1

theorem inter_bound (G H : SimpleGraph n) (b : Nat)
    (hb : ∀ v, deg (graphInter G H) v ≤ b) (S : Finset (Fin n)) :
    (C (graphInter G H) S).card ≤ (b+1)*S.card := by
  calc
    _ ≤ ∑ v ∈ S, (N (graphInter G H) v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ S, (b+1) := Finset.sum_le_sum (fun v _ => by rw [card_N]; exact Nat.add_le_add_right (hb v) 1)
    _ = _ := by simp [Nat.mul_comm]

theorem diff_bound (G H : SimpleGraph n) (S : Finset (Fin n)) :
    n ≤ countFin n (boundaryDiff G H (B S)) +
      (C (graphInter G H) S).card + (univ \ C G S).card := by
  have hsub : C G S \ C (graphInter G H) S ⊆
      univ.filter (fun v => boundaryDiff G H (B S) v = true) := by
    intro v hv
    obtain ⟨hvG,hvI⟩ := mem_sdiff.mp hv
    have hvS : v ∉ S := fun h => hvI (sub_C _ _ h)
    simp only [mem_filter,mem_univ,true_and,boundaryDiff,Bool.and_eq_true,
      Bool.not_eq_true', boundary_iff]
    refine ⟨⟨hvS,hvG⟩, ?_⟩
    cases he : boundary (graphInter G H) (B S) v
    · rfl
    · exact False.elim (hvI ((boundary_iff _ _ _).mp he).2)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_sdiff_add_card_eq_card (inter_sub G H S)
  have h3 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (C G S))
  rw [Finset.card_univ,Fintype.card_fin] at h3
  rw [count_eq]
  omega

theorem parametric (n b c : Nat) (hn : 0 < n) (hc : 1 ≤ c)
    (G H : SimpleGraph n) (hG : IsConnected G)
    (hd : ∀ v, (6*c*(b+1))*(6*c*(b+1)) ≤ deg G v + 1)
    (hb : ∀ v, deg (graphInter G H) v ≤ b) :
    ∃ S : Fin n → Bool, IsConnectedSubset (graphUnion G H) S ∧
      (c-1)*n ≤ c*countFin n (boundaryDiff G H S) := by
  let k := 2*c*(b+1)
  have hk : 0 < k := by dsimp [k]; positivity
  have heq : 3*k = 6*c*(b+1) := by dsimp [k]; ring
  obtain ⟨S,hS,hsize,hcover⟩ := find_set G hn hG k hk (fun v => by rw [heq,card_N]; exact hd v)
  refine ⟨B S, ?_, ?_⟩
  · refine ⟨hS.1, ?_⟩
    intro u v hu hv
    exact reach_mono (fun _ h => h) (fun x y h => by simp [graphUnion,h]) (hS.2 u v hu hv)
  have hdiff := diff_bound G H S
  have hi := inter_bound G H b hb S
  have hD : n ≤ countFin n (boundaryDiff G H (B S)) + (b+1)*S.card + (univ \ C G S).card := by omega
  have hD' := Nat.mul_le_mul_left c hD
  simp only [Nat.mul_add] at hD'
  have h1 : 2 * (c * ((b+1)*S.card)) ≤ n := by
    simpa only [k,Nat.mul_assoc] using hsize
  have h2 : 2 * (c * (univ \ C G S).card) ≤ n := by
    have hq : 2*c ≤ 3*k := by dsimp [k]; nlinarith
    have hm := (Nat.mul_le_mul_right (univ \ C G S).card hq).trans hcover
    simpa only [Nat.mul_assoc] using hm
  rw [Nat.sub_mul, Nat.one_mul]
  omega

theorem example_graphs (n b : Nat) (h : 144*(b+1)*(b+1) ≤ n) :
    ∃ G H : SimpleGraph n, IsConnected G ∧
      (∀ v, 144*(b+1)*(b+1) ≤ deg G v + 1) ∧
      (∀ v, deg (graphInter G H) v ≤ b) := by
  let G : SimpleGraph n :=
    ⟨fun u v => decide (u ≠ v), fun u v => by simp [ne_comm], fun v => by simp⟩
  let H : SimpleGraph n := ⟨fun _ _ => false, fun _ _ => rfl, fun _ => rfl⟩
  refine ⟨G,H,?_,?_,?_⟩
  · intro u v
    by_cases huv : u = v
    · subst v
      exact .refl rfl
    · exact .step (.refl rfl) rfl (by simp [G,huv])
  · intro v
    rw [← card_N]
    have hN : N G v = univ := by
      ext w
      simp only [mem_N,mem_univ,iff_true]
      by_cases hw : w = v
      · exact Or.inl hw
      · exact Or.inr (by simpa [G] using Ne.symm hw)
    simpa [hN] using h
  · intro v
    simp [deg,count_eq,graphInter,H]

theorem necessary (n : Nat) (G H : SimpleGraph n)
    (h : ∀ u v, G.adj u v = true → H.adj u v = true) (S : Fin n → Bool) :
    countFin n (boundaryDiff G H S) = 0 := by
  have he : (graphInter G H).adj = G.adj := by
    funext u v
    cases hv : G.adj u v
    · simp [graphInter,hv]
    · simp [graphInter,hv,h u v hv]
  rw [count_eq]
  simp [boundaryDiff,boundary,he]

end OMA.Aux_mo_365843

theorem OMA.solution : type_of% @OMA.S_mo_365843.main := by
  open OMA.Aux_mo_365843 in
  refine ⟨parametric, ?_, example_graphs, necessary⟩
  intro n b hn G H hG hd hb
  obtain ⟨S,hS,hcard⟩ := parametric n b 2 hn (by decide) G H hG
    (fun v => by have hv := hd v; nlinarith) hb
  exact ⟨S,hS,by simpa using hcard⟩
