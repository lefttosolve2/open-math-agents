import OMAStatements.S_arxiv_2411_16307

namespace D8STS
open OMA.S_arxiv_2411_16307

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
instance tripleDecidable (T : List (Fin 19 × Fin 19 × Fin 19)) (a b c : Fin 19) :
    Decidable (IsTriple T a b c) := by
  unfold IsTriple
  exact (@instDecidableOr _ _ (inferInstanceAs (Decidable ((a,b,c) ∈ T))) (@instDecidableOr _ _ (inferInstanceAs (Decidable ((a,c,b) ∈ T))) (@instDecidableOr _ _ (inferInstanceAs (Decidable ((b,a,c) ∈ T))) (@instDecidableOr _ _ (inferInstanceAs (Decidable ((b,c,a) ∈ T))) (@instDecidableOr _ _ (inferInstanceAs (Decidable ((c,a,b) ∈ T))) (inferInstanceAs (Decidable ((c,b,a) ∈ T))))))))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma rotate {T : List (Fin 19 × Fin 19 × Fin 19)} {a b c : Fin 19}
    (h : IsTriple T a b c) : IsTriple T b c a := by
  unfold IsTriple at *
  tauto
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma certify (T : List (Fin 19 × Fin 19 × Fin 19))
    (q : Fin 19 → Fin 19 → Fin 19) (bad : Fin 19 → Fin 5 → Fin 19)
    (hc : ∀ a b c,IsTriple T a b c ↔ a≠b ∧ q a b=c)
    (hlen : T.length=57)
    (hz : ∀ a c,0≠a → 0≠c → a≠c → IsTriple T (q a c) (q 0 a) (q 0 c))
    (hb : ∀ x,x≠0 → IsTriple T x (bad x 0) (bad x 1) ∧
      IsTriple T x (bad x 2) (bad x 3) ∧
      IsTriple T (bad x 4) (bad x 0) (bad x 2) ∧
      ¬ IsTriple T (bad x 4) (bad x 1) (bad x 3)) :
    IsSTS T ∧ T.length=57 ∧ ∀ x,IsVeblenPoint T x ↔ x=0 := by
  have hsts : IsSTS T := by
    constructor
    · intro t ht
      have h : IsTriple T t.1 t.2.1 t.2.2 := Or.inl ht
      exact ⟨(hc _ _ _ |>.mp h).1,(hc _ _ _ |>.mp (rotate (rotate h))).1.symm,
        (hc _ _ _ |>.mp (rotate h)).1⟩
    · intro a b hab
      refine ⟨q a b,(hc _ _ _).mpr ⟨hab,rfl⟩,?_⟩
      intro c hc'
      exact ((hc _ _ _).mp hc').2.symm
  have hzero : IsVeblenPoint T 0 := by
    intro a b c d t hab hcd htac
    obtain ⟨ha,hb'⟩ := (hc _ _ _).mp hab
    obtain ⟨hc',hd'⟩ := (hc _ _ _).mp hcd
    obtain ⟨hac,ht'⟩ := (hc _ _ _).mp (rotate htac)
    rw [← hb',← hd',← ht']
    exact hz a c ha hc' hac
  refine ⟨hsts,hlen,?_⟩
  intro x
  constructor
  · intro hx
    by_contra hne
    obtain ⟨h1,h2,h3,h4⟩ := hb x hne
    exact h4 (hx _ _ _ _ _ h1 h2 h3)
  · rintro rfl
    exact hzero


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
abbrev GoodRow (q : Fin 19 → Fin 19 → Fin 19) (t : Fin 19 × Fin 19 × Fin 19) : Prop :=
  t.1≠t.2.1 ∧ t.1≠t.2.2 ∧ t.2.1≠t.2.2 ∧
  q t.1 t.2.1=t.2.2 ∧ q t.1 t.2.2=t.2.1 ∧ q t.2.1 t.1=t.2.2 ∧
  q t.2.1 t.2.2=t.1 ∧ q t.2.2 t.1=t.2.1 ∧ q t.2.2 t.2.1=t.1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma character (T : List (Fin 19 × Fin 19 × Fin 19)) (q : Fin 19 → Fin 19 → Fin 19)
    (hrows : T.all (fun t => decide (GoodRow q t))=true)
    (hfind : ∀ a b,a≠b → IsTriple T a b (q a b)) :
    ∀ a b c,IsTriple T a b c ↔ a≠b ∧ q a b=c := by
  have hr : ∀ t∈T,GoodRow q t := by
    intro t ht
    exact of_decide_eq_true ((List.all_eq_true.mp hrows) t ht)
  intro a b c
  constructor
  · intro h
    unfold IsTriple at h
    rcases h with h|h|h|h|h|h
    · obtain ⟨hxy,hxz,hyz,h1,h2,h3,h4,h5,h6⟩ := hr _ h
      exact ⟨hxy,h1⟩
    · obtain ⟨hxy,hxz,hyz,h1,h2,h3,h4,h5,h6⟩ := hr _ h
      exact ⟨hxz,h2⟩
    · obtain ⟨hxy,hxz,hyz,h1,h2,h3,h4,h5,h6⟩ := hr _ h
      exact ⟨hxy.symm,h3⟩
    · obtain ⟨hxy,hxz,hyz,h1,h2,h3,h4,h5,h6⟩ := hr _ h
      exact ⟨hxz.symm,h5⟩
    · obtain ⟨hxy,hxz,hyz,h1,h2,h3,h4,h5,h6⟩ := hr _ h
      exact ⟨hyz,h4⟩
    · obtain ⟨hxy,hxz,hyz,h1,h2,h3,h4,h5,h6⟩ := hr _ h
      exact ⟨hyz.symm,h6⟩
  · rintro ⟨hab,rfl⟩
    exact hfind a b hab
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def q0 : Fin 19 → Fin 19 → Fin 19 :=
  ![![0,10,11,12,13,14,15,16,17,18,1,2,3,4,5,6,7,8,9],
    ![10,1,3,2,7,9,8,4,6,5,0,12,11,16,18,17,13,15,14],
    ![11,3,2,1,9,8,7,6,5,4,12,0,10,18,17,16,15,14,13],
    ![12,2,1,3,8,7,9,5,4,6,11,10,0,17,16,18,14,13,15],
    ![13,7,9,8,4,6,5,1,3,2,16,18,17,0,15,14,10,12,11],
    ![14,9,8,7,6,5,4,3,2,1,18,17,16,15,0,13,12,11,10],
    ![15,8,7,9,5,4,6,2,1,3,17,16,18,14,13,0,11,10,12],
    ![16,4,6,5,1,3,2,7,9,8,13,15,14,10,12,11,0,18,17],
    ![17,6,5,4,3,2,1,9,8,7,15,14,13,12,11,10,18,0,16],
    ![18,5,4,6,2,1,3,8,7,9,14,13,15,11,10,12,17,16,0],
    ![1,0,12,11,16,18,17,13,15,14,10,3,2,7,9,8,4,6,5],
    ![2,12,0,10,18,17,16,15,14,13,3,11,1,9,8,7,6,5,4],
    ![3,11,10,0,17,16,18,14,13,15,2,1,12,8,7,9,5,4,6],
    ![4,16,18,17,0,15,14,10,12,11,7,9,8,13,6,5,1,3,2],
    ![5,18,17,16,15,0,13,12,11,10,9,8,7,6,14,4,3,2,1],
    ![6,17,16,18,14,13,0,11,10,12,8,7,9,5,4,15,2,1,3],
    ![7,13,15,14,10,12,11,0,18,17,4,6,5,1,3,2,16,9,8],
    ![8,15,14,13,12,11,10,18,0,16,6,5,4,3,2,1,9,17,7],
    ![9,14,13,15,11,10,12,17,16,0,5,4,6,2,1,3,8,7,18]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def bad0 : Fin 19 → Fin 5 → Fin 19 :=
  ![![0,0,0,0,0],
    ![2,3,4,7,9],
    ![1,3,4,9,7],
    ![1,2,4,8,7],
    ![1,7,2,9,3],
    ![1,9,2,8,3],
    ![1,8,2,7,3],
    ![1,4,2,6,3],
    ![1,6,2,5,3],
    ![1,5,2,4,3],
    ![2,12,4,16,9],
    ![1,12,4,18,7],
    ![1,11,4,17,7],
    ![1,16,2,18,3],
    ![1,18,2,17,3],
    ![1,17,2,16,3],
    ![1,13,2,15,3],
    ![1,15,2,14,3],
    ![1,14,2,13,3]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def rows0 : S0.all (fun t => decide (GoodRow q0 t))=true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def find0 : ∀ a b : Fin 19,a≠b → IsTriple S0 a b (q0 a b) := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma char0 : ∀ a b c : Fin 19,IsTriple S0 a b c ↔ a≠b ∧ q0 a b=c := character S0 q0 rows0 find0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def zeroTable0 : ∀ a c : Fin 19,(0 : Fin 19)≠a → (0 : Fin 19)≠c → a≠c → q0 0 a≠q0 0 c ∧ q0 (q0 0 a) (q0 0 c)=q0 a c := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma zero0 : ∀ a c : Fin 19,(0 : Fin 19)≠a → (0 : Fin 19)≠c → a≠c → IsTriple S0 (q0 a c) (q0 0 a) (q0 0 c) := by
  intro a c ha hc hac
  exact rotate (rotate ((char0 _ _ _).mpr (zeroTable0 a c ha hc hac)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def badCert0 : ∀ x : Fin 19,x≠0 → IsTriple S0 x (bad0 x 0) (bad0 x 1) ∧ IsTriple S0 x (bad0 x 2) (bad0 x 3) ∧ IsTriple S0 (bad0 x 4) (bad0 x 0) (bad0 x 2) ∧ ¬ IsTriple S0 (bad0 x 4) (bad0 x 1) (bad0 x 3) := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma good0 : IsSTS S0 ∧ S0.length=57 ∧ ∀ x : Fin 19,IsVeblenPoint S0 x ↔ x=0 := certify S0 q0 bad0 char0 (by decide) zero0 badCert0
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def q1 : Fin 19 → Fin 19 → Fin 19 :=
  ![![0,10,11,12,13,14,15,16,17,18,1,2,3,4,5,6,7,8,9],
    ![10,1,3,2,7,9,8,4,6,5,0,12,11,16,18,17,13,15,14],
    ![11,3,2,1,9,8,7,6,5,4,12,0,10,18,17,16,15,14,13],
    ![12,2,1,3,8,7,18,5,4,15,11,10,0,17,16,9,14,13,6],
    ![13,7,9,8,4,6,5,1,3,2,16,18,17,0,15,14,10,12,11],
    ![14,9,8,7,6,5,4,3,2,1,18,17,16,15,0,13,12,11,10],
    ![15,8,7,18,5,4,6,2,1,12,17,16,9,14,13,0,11,10,3],
    ![16,4,6,5,1,3,2,7,9,8,13,15,14,10,12,11,0,18,17],
    ![17,6,5,4,3,2,1,9,8,7,15,14,13,12,11,10,18,0,16],
    ![18,5,4,15,2,1,12,8,7,9,14,13,6,11,10,3,17,16,0],
    ![1,0,12,11,16,18,17,13,15,14,10,3,2,7,9,8,4,6,5],
    ![2,12,0,10,18,17,16,15,14,13,3,11,1,9,8,7,6,5,4],
    ![3,11,10,0,17,16,9,14,13,6,2,1,12,8,7,18,5,4,15],
    ![4,16,18,17,0,15,14,10,12,11,7,9,8,13,6,5,1,3,2],
    ![5,18,17,16,15,0,13,12,11,10,9,8,7,6,14,4,3,2,1],
    ![6,17,16,9,14,13,0,11,10,3,8,7,18,5,4,15,2,1,12],
    ![7,13,15,14,10,12,11,0,18,17,4,6,5,1,3,2,16,9,8],
    ![8,15,14,13,12,11,10,18,0,16,6,5,4,3,2,1,9,17,7],
    ![9,14,13,6,11,10,3,17,16,0,5,4,15,2,1,12,8,7,18]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def bad1 : Fin 19 → Fin 5 → Fin 19 :=
  ![![0,0,0,0,0],
    ![2,3,4,7,9],
    ![1,3,4,9,7],
    ![1,2,4,8,7],
    ![1,7,2,9,3],
    ![1,9,2,8,3],
    ![1,8,2,7,3],
    ![1,4,2,6,3],
    ![1,6,2,5,3],
    ![1,5,2,4,3],
    ![2,12,4,16,9],
    ![1,12,4,18,7],
    ![1,11,4,17,7],
    ![1,16,2,18,3],
    ![1,18,2,17,3],
    ![1,17,2,16,3],
    ![1,13,2,15,3],
    ![1,15,2,14,3],
    ![1,14,2,13,3]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def rows1 : S1.all (fun t => decide (GoodRow q1 t))=true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def find1 : ∀ a b : Fin 19,a≠b → IsTriple S1 a b (q1 a b) := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma char1 : ∀ a b c : Fin 19,IsTriple S1 a b c ↔ a≠b ∧ q1 a b=c := character S1 q1 rows1 find1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def zeroTable1 : ∀ a c : Fin 19,(0 : Fin 19)≠a → (0 : Fin 19)≠c → a≠c → q1 0 a≠q1 0 c ∧ q1 (q1 0 a) (q1 0 c)=q1 a c := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma zero1 : ∀ a c : Fin 19,(0 : Fin 19)≠a → (0 : Fin 19)≠c → a≠c → IsTriple S1 (q1 a c) (q1 0 a) (q1 0 c) := by
  intro a c ha hc hac
  exact rotate (rotate ((char1 _ _ _).mpr (zeroTable1 a c ha hc hac)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def badCert1 : ∀ x : Fin 19,x≠0 → IsTriple S1 x (bad1 x 0) (bad1 x 1) ∧ IsTriple S1 x (bad1 x 2) (bad1 x 3) ∧ IsTriple S1 (bad1 x 4) (bad1 x 0) (bad1 x 2) ∧ ¬ IsTriple S1 (bad1 x 4) (bad1 x 1) (bad1 x 3) := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma good1 : IsSTS S1 ∧ S1.length=57 ∧ ∀ x : Fin 19,IsVeblenPoint S1 x ↔ x=0 := certify S1 q1 bad1 char1 (by decide) zero1 badCert1
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def q2 : Fin 19 → Fin 19 → Fin 19 :=
  ![![0,10,11,12,13,14,15,16,17,18,1,2,3,4,5,6,7,8,9],
    ![10,1,3,2,7,9,8,4,6,5,0,12,11,16,18,17,13,15,14],
    ![11,3,2,1,9,8,7,6,5,4,12,0,10,18,17,16,15,14,13],
    ![12,2,1,3,8,7,18,5,4,15,11,10,0,17,16,9,14,13,6],
    ![13,7,9,8,4,6,5,1,3,2,16,18,17,0,15,14,10,12,11],
    ![14,9,8,7,6,5,4,3,2,1,18,17,16,15,0,13,12,11,10],
    ![15,8,7,18,5,4,6,2,1,12,17,16,9,14,13,0,11,10,3],
    ![16,4,6,5,1,3,2,7,18,17,13,15,14,10,12,11,0,9,8],
    ![17,6,5,4,3,2,1,18,8,16,15,14,13,12,11,10,9,0,7],
    ![18,5,4,15,2,1,12,17,16,9,14,13,6,11,10,3,8,7,0],
    ![1,0,12,11,16,18,17,13,15,14,10,3,2,7,9,8,4,6,5],
    ![2,12,0,10,18,17,16,15,14,13,3,11,1,9,8,7,6,5,4],
    ![3,11,10,0,17,16,9,14,13,6,2,1,12,8,7,18,5,4,15],
    ![4,16,18,17,0,15,14,10,12,11,7,9,8,13,6,5,1,3,2],
    ![5,18,17,16,15,0,13,12,11,10,9,8,7,6,14,4,3,2,1],
    ![6,17,16,9,14,13,0,11,10,3,8,7,18,5,4,15,2,1,12],
    ![7,13,15,14,10,12,11,0,9,8,4,6,5,1,3,2,16,18,17],
    ![8,15,14,13,12,11,10,9,0,7,6,5,4,3,2,1,18,17,16],
    ![9,14,13,6,11,10,3,8,7,0,5,4,15,2,1,12,17,16,18]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
def bad2 : Fin 19 → Fin 5 → Fin 19 :=
  ![![0,0,0,0,0],
    ![2,3,4,7,9],
    ![1,3,4,9,7],
    ![1,2,4,8,7],
    ![1,7,2,9,3],
    ![1,9,2,8,3],
    ![1,8,2,7,3],
    ![1,4,2,6,3],
    ![1,6,2,5,3],
    ![1,5,2,4,3],
    ![2,12,4,16,9],
    ![1,12,4,18,7],
    ![1,11,4,17,7],
    ![1,16,2,18,3],
    ![1,18,2,17,3],
    ![1,17,2,16,3],
    ![1,13,2,15,3],
    ![1,15,2,14,3],
    ![1,14,2,13,3]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def rows2 : S2.all (fun t => decide (GoodRow q2 t))=true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def find2 : ∀ a b : Fin 19,a≠b → IsTriple S2 a b (q2 a b) := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma char2 : ∀ a b c : Fin 19,IsTriple S2 a b c ↔ a≠b ∧ q2 a b=c := character S2 q2 rows2 find2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def zeroTable2 : ∀ a c : Fin 19,(0 : Fin 19)≠a → (0 : Fin 19)≠c → a≠c → q2 0 a≠q2 0 c ∧ q2 (q2 0 a) (q2 0 c)=q2 a c := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma zero2 : ∀ a c : Fin 19,(0 : Fin 19)≠a → (0 : Fin 19)≠c → a≠c → IsTriple S2 (q2 a c) (q2 0 a) (q2 0 c) := by
  intro a c ha hc hac
  exact rotate (rotate ((char2 _ _ _).mpr (zeroTable2 a c ha hc hac)))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private def badCert2 : ∀ x : Fin 19,x≠0 → IsTriple S2 x (bad2 x 0) (bad2 x 1) ∧ IsTriple S2 x (bad2 x 2) (bad2 x 3) ∧ IsTriple S2 (bad2 x 4) (bad2 x 0) (bad2 x 2) ∧ ¬ IsTriple S2 (bad2 x 4) (bad2 x 1) (bad2 x 3) := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma good2 : IsSTS S2 ∧ S2.length=57 ∧ ∀ x : Fin 19,IsVeblenPoint S2 x ↔ x=0 := certify S2 q2 bad2 char2 (by decide) zero2 badCert2
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma whole : ∀ T ∈ [S0,S1,S2],IsSTS T ∧ T.length=57 ∧
    ∀ x : Fin 19,IsVeblenPoint T x ↔ x=0 := by
  intro T hT
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hT
  rcases hT with rfl | rfl | rfl
  · exact good0
  · exact good1
  · exact good2
end D8STS

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_16307.main := D8STS.whole
