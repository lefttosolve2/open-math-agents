import A24LowPrimes

/-! Additional prime certificates for the factor hints. -/
namespace Erdos1052.Fifth73.Cert
set_option maxRecDepth 8192

theorem prime113 : Nat.Prime 113 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,7]) (top:=[112,98,18,40,27,3,1])
    (ts:=[(112,[98,18,40,27,3,1]),(49,[7,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime7,by simp⟩
  · decide +kernel
theorem prime149 : Nat.Prime 149 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,37]) (top:=[148,105,53,65,16,4,2,1])
    (ts:=[(148,[105,53,65,16,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime37,by simp⟩
  · decide +kernel
theorem prime173 : Nat.Prime 173 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,43]) (top:=[172,80,46,159,32,4,2,1])
    (ts:=[(172,[80,46,159,32,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime43,by simp⟩
  · decide +kernel
theorem prime197 : Nat.Prime 197 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,7,7]) (top:=[196,183,105,156,64,8,2,1])
    (ts:=[(196,[183,105,156,64,8,2,1]),(104,[33,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime7,prime7,by simp⟩
  · decide +kernel
theorem prime229 : Nat.Prime 229 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,19]) (top:=[228,122,196,215,98,216,6,1])
    (ts:=[(228,[122,196,215,98,216,6,1]),(134,[135,140,93,151,36,6,1]),(165,[169,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime19,by simp⟩
  · decide +kernel
theorem prime241 : Nat.Prime 241 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,2,3,5]) (top:=[240,177,30,111,46,102,7,1])
    (ts:=[(240,[177,30,111,46,102,7,1]),(15,[16,237,113,178,49,7,1]),(91,[36,235,41,102,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime5,by simp⟩
  · decide +kernel
theorem prime257 : Nat.Prime 257 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,2,2,2,2]) (top:=[256,241,64,249,136,81,9,3,1])
    (ts:=[(256,[241,64,249,136,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime2,by simp⟩
  · decide +kernel
theorem prime269 : Nat.Prime 269 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,67]) (top:=[268,187,94,169,256,16,4,2,1])
    (ts:=[(268,[187,94,169,256,16,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime67,by simp⟩
  · decide +kernel
theorem prime277 : Nat.Prime 277 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,3,23]) (top:=[276,217,189,167,55,71,25,5,1])
    (ts:=[(276,[217,189,167,55,71,25,5,1]),(116,[117,35,227,78,25,5,1]),(27,[113,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime23,by simp⟩
  · decide +kernel
theorem prime313 : Nat.Prime 313 := by
  apply lucas_by_trace (a:=10) (fs:=[2,2,2,3,13]) (top:=[312,25,5,60,56,297,100,10,1])
    (ts:=[(312,[25,5,60,56,297,100,10,1]),(214,[215,284,43,278,61,10,1]),(103,[286,278,61,10,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime13,by simp⟩
  · decide +kernel
theorem prime317 : Nat.Prime 317 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,79]) (top:=[316,203,215,287,195,16,4,2,1])
    (ts:=[(316,[203,215,287,195,16,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime79,by simp⟩
  · decide +kernel
theorem prime349 : Nat.Prime 349 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,29]) (top:=[348,213,242,11,326,32,4,2,1])
    (ts:=[(348,[213,242,11,326,32,4,2,1]),(226,[227,24,330,128,8,2,1]),(257,[64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime29,by simp⟩
  · decide +kernel
theorem prime373 : Nat.Prime 373 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,31]) (top:=[372,104,134,211,183,32,4,2,1])
    (ts:=[(372,[104,134,211,183,32,4,2,1]),(284,[285,304,317,128,8,2,1]),(366,[64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime31,by simp⟩
  · decide +kernel
theorem prime389 : Nat.Prime 389 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,97]) (top:=[388,115,58,35,206,64,8,2,1])
    (ts:=[(388,[115,58,35,206,64,8,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime97,by simp⟩
  · decide +kernel
theorem prime409 : Nat.Prime 409 := by
  apply lucas_by_trace (a:=21) (fs:=[2,2,2,3,17]) (top:=[408,143,31,105,259,48,263,21,1])
    (ts:=[(408,[143,31,105,259,48,263,21,1]),(355,[356,360,183,309,206,32,21,1]),(5,[259,48,263,21,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime17,by simp⟩
  · decide +kernel
theorem prime421 : Nat.Prime 421 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,7]) (top:=[420,29,406,201,193,64,8,2,1])
    (ts:=[(420,[29,406,201,193,64,8,2,1]),(400,[401,188,141,256,16,4,2,1]),(279,[67,151,182,32,4,2,1]),(370,[269,351,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime7,by simp⟩
  · decide +kernel
theorem prime457 : Nat.Prime 457 := by
  apply lucas_by_trace (a:=13) (fs:=[2,2,2,3,19]) (top:=[456,348,207,165,58,132,369,13,1])
    (ts:=[(456,[348,207,165,58,132,369,13,1]),(323,[324,18,240,372,227,169,13,1]),(347,[168,432,369,13,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime19,by simp⟩
  · decide +kernel
theorem prime461 : Nat.Prime 461 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,5,23]) (top:=[460,48,255,227,249,128,8,2,1])
    (ts:=[(460,[48,255,227,249,128,8,2,1]),(88,[347,252,204,32,4,2,1]),(262,[102,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime23,by simp⟩
  · decide +kernel
theorem prime127 : Nat.Prime 127 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,3,7]) (top:=[126,114,66,28,27,3,1])
    (ts:=[(126,[114,66,28,27,3,1]),(107,[108,121,116,9,3,1]),(4,[125,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime3,prime7,by simp⟩
  · decide +kernel
theorem prime509 : Nat.Prime 509 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,127]) (top:=[508,301,151,432,192,128,8,2,1])
    (ts:=[(508,[301,151,432,192,128,8,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime127,by simp⟩
  · decide +kernel
theorem prime521 : Nat.Prime 521 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,5,13]) (top:=[520,235,315,288,138,309,81,9,3,1])
    (ts:=[(520,[235,315,288,138,309,81,9,3,1]),(25,[5,322,63,208,27,3,1]),(422,[237,176,243,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime5,prime13,by simp⟩
  · decide +kernel
theorem prime541 : Nat.Prime 541 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,3,5]) (top:=[540,52,297,430,75,256,16,4,2,1])
    (ts:=[(540,[52,297,430,75,256,16,4,2,1]),(129,[130,325,472,425,32,4,2,1]),(48,[313,497,77,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime3,prime5,by simp⟩
  · decide +kernel
theorem prime139 : Nat.Prime 139 := by
  apply lucas_by_trace (a:=2) (fs:=[2,3,23]) (top:=[138,25,134,117,16,4,2,1])
    (ts:=[(138,[25,134,117,16,4,2,1]),(96,[97,102,32,4,2,1]),(64,[8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime23,by simp⟩
  · decide +kernel
theorem prime557 : Nat.Prime 557 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,139]) (top:=[556,118,219,137,177,256,16,4,2,1])
    (ts:=[(556,[118,219,137,177,256,16,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime139,by simp⟩
  · decide +kernel
theorem prime569 : Nat.Prime 569 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,71]) (top:=[568,483,277,148,492,302,81,9,3,1])
    (ts:=[(568,[483,277,148,492,302,81,9,3,1]),(302,[81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime71,by simp⟩
  · decide +kernel
theorem prime577 : Nat.Prime 577 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,2,2,2,3,3]) (top:=[576,553,391,171,400,557,48,25,5,1])
    (ts:=[(576,[553,391,171,400,557,48,25,5,1]),(363,[364,57,513,385,46,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime3,prime3,by simp⟩
  · decide +kernel
theorem prime601 : Nat.Prime 601 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,5,5]) (top:=[600,476,59,449,363,63,598,49,7,1])
    (ts:=[(600,[476,59,449,363,63,598,49,7,1]),(576,[577,481,295,574,454,343,7,1]),(423,[569,416,355,173,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime5,by simp⟩
  · decide +kernel
theorem prime613 : Nat.Prime 613 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,17]) (top:=[612,578,17,505,173,512,16,4,2,1])
    (ts:=[(612,[578,17,505,173,512,16,4,2,1]),(65,[66,436,38,418,64,8,2,1]),(586,[393,512,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime17,by simp⟩
  · decide +kernel
theorem prime641 : Nat.Prime 641 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,2,2,2,5]) (top:=[640,487,318,601,160,77,243,9,3,1])
    (ts:=[(640,[487,318,601,160,77,243,9,3,1]),(357,[169,628,366,151,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime5,by simp⟩
  · decide +kernel
theorem prime661 : Nat.Prime 661 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,11]) (top:=[660,555,278,40,230,363,32,4,2,1])
    (ts:=[(660,[555,278,40,230,363,32,4,2,1]),(296,[297,309,356,260,64,8,2,1]),(247,[255,310,97,256,16,4,2,1]),(634,[204,379,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime11,by simp⟩
  · decide +kernel
theorem prime673 : Nat.Prime 673 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,2,2,3,7]) (top:=[672,58,609,464,118,395,433,25,5,1])
    (ts:=[(672,[58,609,464,118,395,433,25,5,1]),(255,[256,16,669,557,57,125,5,1]),(620,[444,617,453,146,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime3,prime7,by simp⟩
  · decide +kernel
theorem prime709 : Nat.Prime 709 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,59]) (top:=[708,96,403,457,569,630,32,4,2,1])
    (ts:=[(708,[96,403,457,569,630,32,4,2,1]),(227,[228,187,514,77,128,8,2,1]),(551,[64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime59,by simp⟩
  · decide +kernel
theorem prime733 : Nat.Prime 733 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,61]) (top:=[732,380,368,366,264,172,446,36,6,1])
    (ts:=[(732,[380,368,366,264,172,446,36,6,1]),(425,[426,493,536,80,663,216,6,1]),(299,[477,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime61,by simp⟩
  · decide +kernel
theorem prime757 : Nat.Prime 757 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,3,7]) (top:=[756,87,44,551,291,534,32,4,2,1])
    (ts:=[(756,[87,44,551,291,534,32,4,2,1]),(27,[28,679,310,217,128,8,2,1]),(232,[127,114,622,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime3,prime7,by simp⟩
  · decide +kernel
theorem prime761 : Nat.Prime 761 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,2,5,19]) (top:=[760,39,62,538,174,199,166,36,6,1])
    (ts:=[(760,[39,62,538,174,199,166,36,6,1]),(67,[593,648,208,534,535,36,6,1]),(498,[487,160,166,36,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime5,prime19,by simp⟩
  · decide +kernel
theorem prime773 : Nat.Prime 773 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,193]) (top:=[772,317,159,576,24,231,64,8,2,1])
    (ts:=[(772,[317,159,576,24,231,64,8,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime193,by simp⟩
  · decide +kernel
theorem prime797 : Nat.Prime 797 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,199]) (top:=[796,215,108,120,366,111,64,8,2,1])
    (ts:=[(796,[215,108,120,366,111,64,8,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime199,by simp⟩
  · decide +kernel
theorem prime809 : Nat.Prime 809 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,101]) (top:=[808,491,239,401,181,737,729,27,3,1])
    (ts:=[(808,[491,239,401,181,737,729,27,3,1]),(89,[81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime101,by simp⟩
  · decide +kernel
theorem prime857 : Nat.Prime 857 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,107]) (top:=[856,207,669,306,110,303,729,27,3,1])
    (ts:=[(856,[207,669,306,110,303,729,27,3,1]),(562,[81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime107,by simp⟩
  · decide +kernel
theorem prime881 : Nat.Prime 881 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,5,11]) (top:=[880,387,662,767,427,594,729,27,3,1])
    (ts:=[(880,[387,662,767,427,594,729,27,3,1]),(286,[418,639,832,66,243,9,3,1]),(171,[791,484,22,243,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime5,prime11,by simp⟩
  · decide +kernel
theorem prime929 : Nat.Prime 929 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,2,29]) (top:=[928,605,671,889,701,477,329,27,3,1])
    (ts:=[(928,[605,671,889,701,477,329,27,3,1]),(347,[577,58,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime29,by simp⟩
  · decide +kernel
theorem prime937 : Nat.Prime 937 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,3,3,13]) (top:=[936,741,67,759,476,695,354,125,5,1])
    (ts:=[(936,[741,67,759,476,695,354,125,5,1]),(614,[615,408,177,846,417,625,25,5,1]),(911,[781,544,417,625,25,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime3,prime13,by simp⟩
  · decide +kernel
theorem prime977 : Nat.Prime 977 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,61]) (top:=[976,252,439,620,265,685,233,27,3,1])
    (ts:=[(976,[252,439,620,265,685,233,27,3,1]),(101,[699,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime61,by simp⟩
  · decide +kernel
theorem prime1009 : Nat.Prime 1009 := by
  apply lucas_by_trace (a:=11) (fs:=[2,2,2,2,3,3,7]) (top:=[1008,469,762,179,115,182,354,322,11,1])
    (ts:=[(1008,[469,762,179,115,182,354,322,11,1]),(374,[375,160,648,170,980,620,121,11,1]),(935,[904,670,82,456,515,121,11,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime3,prime7,by simp⟩
  · decide +kernel
theorem prime1021 : Nat.Prime 1021 := by
  apply lucas_by_trace (a:=10) (fs:=[2,2,3,5,17]) (top:=[1020,374,912,341,931,920,326,1000,10,1])
    (ts:=[(1020,[374,912,341,931,920,326,1000,10,1]),(652,[653,171,686,383,301,963,100,10,1]),(802,[432,637,229,491,441,1000,10,1]),(81,[1012,920,326,1000,10,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime17,by simp⟩
  · decide +kernel
theorem prime131 : Nat.Prime 131 := by
  apply lucas_by_trace (a:=2) (fs:=[2,5,13]) (top:=[130,117,36,125,16,4,2,1])
    (ts:=[(130,[117,36,125,16,4,2,1]),(53,[70,64,8,2,1]),(107,[32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime5,prime13,by simp⟩
  · decide +kernel
theorem prime1049 : Nat.Prime 1049 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,131]) (top:=[1048,623,461,330,800,1006,267,81,9,3,1])
    (ts:=[(1048,[623,461,330,800,1006,267,81,9,3,1]),(267,[81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime131,by simp⟩
  · decide +kernel
theorem prime1069 : Nat.Prime 1069 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,89]) (top:=[1068,249,1045,498,819,53,217,227,36,6,1])
    (ts:=[(1068,[249,1045,498,819,53,217,227,36,6,1]),(86,[87,1035,378,171,905,293,36,6,1]),(85,[689,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime89,by simp⟩
  · decide +kernel
theorem prime1093 : Nat.Prime 1093 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,3,7,13]) (top:=[1092,563,582,626,360,434,424,625,25,5,1])
    (ts:=[(1092,[563,582,626,360,434,424,625,25,5,1]),(151,[152,241,592,930,536,939,25,5,1]),(9,[1090,303,1013,1027,625,25,5,1]),(124,[713,186,763,939,25,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime7,prime13,by simp⟩
  · decide +kernel
theorem prime1097 : Nat.Prime 1097 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,137]) (top:=[1096,341,486,725,614,226,1076,81,9,3,1])
    (ts:=[(1096,[341,486,725,614,226,1076,81,9,3,1]),(1076,[81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime137,by simp⟩
  · decide +kernel
theorem prime1109 : Nat.Prime 1109 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,277]) (top:=[1108,354,732,1011,849,210,256,16,4,2,1])
    (ts:=[(1108,[354,732,1011,849,210,256,16,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime277,by simp⟩
  · decide +kernel
theorem prime1181 : Nat.Prime 1181 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,5,59]) (top:=[1180,938,392,999,1048,324,18,39,49,7,1])
    (ts:=[(1180,[938,392,999,1048,324,18,39,49,7,1]),(656,[1100,1006,1147,190,386,343,7,1]),(523,[126,273,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime59,by simp⟩
  · decide +kernel
theorem prime1213 : Nat.Prime 1213 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,101]) (top:=[1212,495,248,647,602,136,512,16,4,2,1])
    (ts:=[(1212,[495,248,647,602,136,512,16,4,2,1]),(217,[218,542,739,426,457,64,8,2,1]),(457,[64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime101,by simp⟩
  · decide +kernel
theorem prime307 : Nat.Prime 307 := by
  apply lucas_by_trace (a:=5) (fs:=[2,3,3,17]) (top:=[306,201,87,98,298,11,25,5,1])
    (ts:=[(306,[201,87,98,298,11,25,5,1]),(289,[290,241,103,275,125,5,1]),(81,[298,11,25,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime3,prime17,by simp⟩
  · decide +kernel
theorem prime1229 : Nat.Prime 1229 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,307]) (top:=[1228,632,298,873,454,734,512,16,4,2,1])
    (ts:=[(1228,[632,298,873,454,734,512,16,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime307,by simp⟩
  · decide +kernel
theorem prime1249 : Nat.Prime 1249 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,2,2,3,13]) (top:=[1248,585,911,695,672,267,915,1152,49,7,1])
    (ts:=[(1248,[585,911,695,672,267,915,1152,49,7,1]),(1155,[1156,34,137,780,1173,243,343,7,1]),(994,[372,1061,346,243,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime3,prime13,by simp⟩
  · decide +kernel
theorem prime1277 : Nat.Prime 1277 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,11,29]) (top:=[1276,113,1220,977,509,718,512,16,4,2,1])
    (ts:=[(1276,[113,1220,977,509,718,512,16,4,2,1]),(135,[240,957,1060,128,8,2,1]),(964,[636,771,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime11,prime29,by simp⟩
  · decide +kernel
theorem prime1297 : Nat.Prime 1297 := by
  apply lucas_by_trace (a:=10) (fs:=[2,2,2,2,3,3,3,3]) (top:=[1296,1261,216,355,243,507,300,131,100,10,1])
    (ts:=[(1296,[1261,216,355,243,507,300,131,100,10,1]),(365,[366,170,398,1060,393,13,1000,10,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime3,prime3,prime3,by simp⟩
  · decide +kernel
theorem prime1361 : Nat.Prime 1361 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,5,17]) (top:=[1360,747,114,574,460,1179,526,243,9,3,1])
    (ts:=[(1360,[747,114,574,460,1179,526,243,9,3,1]),(211,[1052,268,1136,317,1117,81,9,3,1]),(260,[656,393,526,243,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime5,prime17,by simp⟩
  · decide +kernel
theorem prime1409 : Nat.Prime 1409 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,2,2,2,11]) (top:=[1408,957,72,1254,327,415,1022,243,9,3,1])
    (ts:=[(1408,[957,72,1254,327,415,1022,243,9,3,1]),(992,[49,7,362,925,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime11,by simp⟩
  · decide +kernel
theorem prime1429 : Nat.Prime 1429 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,7,17]) (top:=[1428,620,790,555,569,796,1107,631,36,6,1])
    (ts:=[(1428,[620,790,555,569,796,1107,631,36,6,1]),(664,[665,1301,686,799,469,1281,216,6,1]),(792,[1227,99,456,926,928,216,6,1]),(1294,[770,609,899,631,36,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime7,prime17,by simp⟩
  · decide +kernel
theorem prime1453 : Nat.Prime 1453 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,11,11]) (top:=[1452,497,249,1405,1189,946,595,32,4,2,1])
    (ts:=[(1452,[497,249,1405,1189,946,595,32,4,2,1]),(759,[760,557,410,978,802,128,8,2,1]),(131,[86,559,151,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime11,prime11,by simp⟩
  · decide +kernel
theorem prime1481 : Nat.Prime 1481 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,5,37]) (top:=[1480,1016,826,1033,74,122,908,243,9,3,1])
    (ts:=[(1480,[1016,826,1033,74,122,908,243,9,3,1]),(1383,[757,443,813,1256,430,81,9,3,1]),(1217,[937,1290,243,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime5,prime37,by simp⟩
  · decide +kernel
theorem prime1493 : Nat.Prime 1493 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,373]) (top:=[1492,432,963,120,444,934,555,32,4,2,1])
    (ts:=[(1492,[432,963,120,444,934,555,32,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime373,by simp⟩
  · decide +kernel
theorem prime1637 : Nat.Prime 1637 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,409]) (top:=[1636,316,977,231,382,843,822,64,8,2,1])
    (ts:=[(1636,[316,977,231,382,843,822,64,8,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime409,by simp⟩
  · decide +kernel
theorem prime1669 : Nat.Prime 1669 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,139]) (top:=[1668,1449,725,689,180,43,1516,64,8,2,1])
    (ts:=[(1668,[1449,725,689,180,43,1516,64,8,2,1]),(248,[249,1152,1645,994,890,256,16,4,2,1]),(758,[64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime139,by simp⟩
  · decide +kernel
theorem prime1693 : Nat.Prime 1693 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,47]) (top:=[1692,92,800,20,1369,37,1420,64,8,2,1])
    (ts:=[(1692,[92,800,20,1369,37,1420,64,8,2,1]),(1259,[1260,989,1461,321,711,256,16,4,2,1]),(642,[1422,512,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime47,by simp⟩
  · decide +kernel
theorem prime1721 : Nat.Prime 1721 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,5,43]) (top:=[1720,473,232,1464,1674,543,677,729,27,3,1])
    (ts:=[(1720,[473,232,1464,1674,543,677,729,27,3,1]),(399,[911,1045,1470,1617,535,243,9,3,1]),(1393,[539,535,243,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime5,prime43,by simp⟩
  · decide +kernel
theorem prime1741 : Nat.Prime 1741 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,29]) (top:=[1740,59,1711,891,979,556,1228,64,8,2,1])
    (ts:=[(1740,[59,1711,891,979,556,1228,64,8,2,1]),(356,[357,1629,1648,889,994,512,16,4,2,1]),(1697,[1616,1067,627,988,1024,32,4,2,1]),(1721,[966,1430,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime29,by simp⟩
  · decide +kernel
theorem prime1789 : Nat.Prime 1789 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,149]) (top:=[1788,1065,776,70,1483,1000,1121,142,216,6,1])
    (ts:=[(1788,[1065,776,70,1483,1000,1121,142,216,6,1]),(152,[153,919,1200,1148,888,259,1296,36,6,1]),(485,[142,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime149,by simp⟩
  · decide +kernel
theorem prime1861 : Nat.Prime 1861 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,31]) (top:=[1860,61,1830,114,852,327,1496,128,8,2,1])
    (ts:=[(1860,[61,1830,114,852,327,1496,128,8,2,1]),(1406,[1407,1701,1268,1795,1347,512,16,4,2,1]),(758,[1013,415,1714,1081,187,32,4,2,1]),(1547,[654,1131,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime31,by simp⟩
  · decide +kernel
theorem prime1877 : Nat.Prime 1877 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,7,67]) (top:=[1876,137,1808,492,838,110,1368,128,8,2,1])
    (ts:=[(1876,[137,1808,492,838,110,1368,128,8,2,1]),(1130,[1212,1100,1760,1718,256,16,4,2,1]),(55,[1368,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime7,prime67,by simp⟩
  · decide +kernel
theorem prime239 : Nat.Prime 239 := by
  apply lucas_by_trace (a:=7) (fs:=[2,7,17]) (top:=[238,89,230,211,188,104,7,1])
    (ts:=[(238,[89,230,211,188,104,7,1]),(24,[195,121,11,49,7,1]),(211,[188,104,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime7,prime17,by simp⟩
  · decide +kernel
theorem prime1913 : Nat.Prime 1913 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,239]) (top:=[1912,712,922,212,604,1811,469,274,27,3,1])
    (ts:=[(1912,[712,922,212,604,1811,469,274,27,3,1]),(822,[81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime239,by simp⟩
  · decide +kernel
theorem prime2017 : Nat.Prime 2017 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,2,2,3,3,7]) (top:=[2016,229,1579,1909,500,10,1031,1479,125,5,1])
    (ts:=[(2016,[229,1579,1909,500,10,1031,1479,125,5,1]),(294,[295,1252,1717,1856,1613,1328,1108,25,5,1]),(1879,[817,1695,995,1804,669,625,25,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime3,prime3,prime7,by simp⟩
  · decide +kernel
theorem prime2089 : Nat.Prime 2089 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,3,29]) (top:=[2088,1300,1517,487,453,1006,2017,1250,312,49,7,1])
    (ts:=[(2088,[1300,1517,487,453,1006,2017,1250,312,49,7,1]),(1262,[1263,1354,447,403,1516,669,95,49,7,1]),(914,[522,650,394,312,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime3,prime29,by simp⟩
  · decide +kernel
theorem prime2237 : Nat.Prime 2237 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,13,43]) (top:=[2236,1021,1726,1420,72,2231,1326,256,16,4,2,1])
    (ts:=[(2236,[1021,1726,1420,72,2231,1326,256,16,4,2,1]),(214,[1518,1402,1083,1024,32,4,2,1]),(1984,[1101,1481,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime13,prime43,by simp⟩
  · decide +kernel
theorem prime2269 : Nat.Prime 2269 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,3,3,7]) (top:=[2268,1287,1625,1846,1290,1357,1739,256,16,4,2,1])
    (ts:=[(2268,[1287,1625,1846,1290,1357,1739,256,16,4,2,1]),(2186,[2187,178,1730,1491,115,2048,32,4,2,1]),(738,[2020,804,313,298,1024,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime3,prime3,prime7,by simp⟩
  · decide +kernel
theorem prime2273 : Nat.Prime 2273 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,2,71]) (top:=[2272,290,1808,764,1100,1087,1941,2015,81,9,3,1])
    (ts:=[(2272,[290,1808,764,1100,1087,1941,2015,81,9,3,1]),(377,[647,2015,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime71,by simp⟩
  · decide +kernel
theorem prime2281 : Nat.Prime 2281 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,5,19]) (top:=[2280,1571,1207,415,258,1616,1088,714,120,49,7,1])
    (ts:=[(2280,[1571,1207,415,258,1616,1088,714,120,49,7,1]),(663,[664,844,696,2180,1516,835,840,49,7,1]),(633,[1939,125,1964,642,1280,102,343,7,1]),(518,[757,1805,2117,102,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime19,by simp⟩
  · decide +kernel
theorem prime2297 : Nat.Prime 2297 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,7,41]) (top:=[2296,365,1324,1340,1652,1845,1542,135,625,25,5,1])
    (ts:=[(2296,[365,1324,1340,1652,1845,1542,135,625,25,5,1]),(1638,[1066,1108,775,2099,1078,828,25,5,1]),(1862,[834,729,27,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime7,prime41,by simp⟩
  · decide +kernel
theorem prime2309 : Nat.Prime 2309 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,577]) (top:=[2308,1621,811,1077,1412,61,1227,512,16,4,2,1])
    (ts:=[(2308,[1621,811,1077,1412,61,1227,512,16,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime577,by simp⟩
  · decide +kernel
theorem prime2333 : Nat.Prime 2333 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,11,53]) (top:=[2332,2225,1113,1250,2308,540,848,512,16,4,2,1])
    (ts:=[(2332,[2225,1113,1250,2308,540,848,512,16,4,2,1]),(919,[1291,326,119,1193,64,8,2,1]),(593,[1903,2048,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime11,prime53,by simp⟩
  · decide +kernel
theorem prime103 : Nat.Prime 103 := by
  apply lucas_by_trace (a:=5) (fs:=[2,3,17]) (top:=[102,12,34,72,22,5,1])
    (ts:=[(102,[12,34,72,22,5,1]),(56,[57,49,7,25,5,1]),(72,[22,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime17,by simp⟩
  · decide +kernel
theorem prime619 : Nat.Prime 619 := by
  apply lucas_by_trace (a:=2) (fs:=[2,3,103]) (top:=[618,144,12,25,614,512,16,4,2,1])
    (ts:=[(618,[144,12,25,614,512,16,4,2,1]),(366,[367,530,299,382,64,8,2,1]),(64,[8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime103,by simp⟩
  · decide +kernel
theorem prime2477 : Nat.Prime 2477 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,619]) (top:=[2476,915,2019,1115,2039,382,1641,512,16,4,2,1])
    (ts:=[(2476,[915,2019,1115,2039,382,1641,512,16,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime619,by simp⟩
  · decide +kernel
theorem prime2609 : Nat.Prime 2609 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,163]) (top:=[2608,2220,1550,1866,1774,2165,2005,1651,243,9,3,1])
    (ts:=[(2608,[2220,1550,1866,1774,2165,2005,1651,243,9,3,1]),(830,[1343,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime163,by simp⟩
  · decide +kernel
theorem prime2633 : Nat.Prime 2633 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,7,47]) (top:=[2632,1224,1748,550,445,2454,2555,1123,243,9,3,1])
    (ts:=[(2632,[1224,1748,550,445,2454,2555,1123,243,9,3,1]),(1155,[660,451,1159,527,736,243,9,3,1]),(285,[1677,1441,2187,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime7,prime47,by simp⟩
  · decide +kernel
theorem prime223 : Nat.Prime 223 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,37]) (top:=[222,48,219,96,60,27,3,1])
    (ts:=[(222,[48,219,96,60,27,3,1]),(183,[184,136,59,81,9,3,1]),(60,[27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime37,by simp⟩
  · decide +kernel
theorem prime2677 : Nat.Prime 2677 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,223]) (top:=[2676,2127,1613,2566,1907,2029,1869,1024,32,4,2,1])
    (ts:=[(2676,[2127,1613,2566,1907,2029,1869,1024,32,4,2,1]),(1643,[1644,1501,2168,150,979,161,64,8,2,1]),(1419,[64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime223,by simp⟩
  · decide +kernel
theorem prime2689 : Nat.Prime 2689 := by
  apply lucas_by_trace (a:=19) (fs:=[2,2,2,2,2,2,2,3,7]) (top:=[2688,1142,1816,779,490,1972,2327,402,2219,361,19,1])
    (ts:=[(2688,[1142,1816,779,490,1972,2327,402,2219,361,19,1]),(391,[392,2541,2168,1743,1091,1944,2426,1481,19,1]),(749,[308,1864,301,1678,2605,1826,1481,19,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime3,prime7,by simp⟩
  · decide +kernel
theorem prime2749 : Nat.Prime 2749 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,229]) (top:=[2748,2109,590,1869,2358,2113,1000,1921,2278,36,6,1])
    (ts:=[(2748,[2109,590,1869,2358,2113,1000,1921,2278,36,6,1]),(2153,[2154,671,1021,1655,2581,1771,2287,216,6,1]),(431,[2672,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime229,by simp⟩
  · decide +kernel
theorem prime347 : Nat.Prime 347 := by
  apply lucas_by_trace (a:=2) (fs:=[2,173]) (top:=[346,120,193,231,330,32,4,2,1])
    (ts:=[(346,[120,193,231,330,32,4,2,1]),(4,[2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime173,by simp⟩
  · decide +kernel
theorem prime2777 : Nat.Prime 2777 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,347]) (top:=[2776,190,2553,498,866,1349,2366,732,243,9,3,1])
    (ts:=[(2776,[190,2553,498,866,1349,2366,732,243,9,3,1]),(1007,[81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime347,by simp⟩
  · decide +kernel
theorem prime739 : Nat.Prime 739 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,3,41]) (top:=[738,279,292,164,131,526,243,9,3,1])
    (ts:=[(738,[279,292,164,131,526,243,9,3,1]),(320,[321,139,504,483,709,27,3,1]),(478,[469,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime3,prime41,by simp⟩
  · decide +kernel
theorem prime2957 : Nat.Prime 2957 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,739]) (top:=[2956,1222,867,253,1447,1123,2556,2048,32,4,2,1])
    (ts:=[(2956,[1222,867,253,1447,1123,2556,2048,32,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime739,by simp⟩
  · decide +kernel
theorem prime3001 : Nat.Prime 3001 := by
  apply lucas_by_trace (a:=14) (fs:=[2,2,2,3,5,5,5]) (top:=[3000,1648,1663,2547,2780,1458,1305,2410,645,196,14,1])
    (ts:=[(3000,[1648,1663,2547,2780,1458,1305,2410,645,196,14,1]),(934,[935,281,1437,2890,759,1710,378,2744,14,1]),(1998,[797,2383,1512,2487,1677,2064,2404,196,14,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime5,prime5,by simp⟩
  · decide +kernel
theorem prime3037 : Nat.Prime 3037 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,11,23]) (top:=[3036,281,141,874,2508,2648,414,2048,32,4,2,1])
    (ts:=[(3036,[281,141,874,2508,2648,414,2048,32,4,2,1]),(2291,[2292,73,1042,2111,2726,2398,128,8,2,1]),(2889,[1047,1476,549,481,256,16,4,2,1]),(2911,[1703,1793,1759,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime11,prime23,by simp⟩
  · decide +kernel
theorem prime3049 : Nat.Prime 3049 := by
  apply lucas_by_trace (a:=11) (fs:=[2,2,2,3,127]) (top:=[3048,2574,1046,2634,2867,283,1108,1601,2503,121,11,1])
    (ts:=[(3048,[2574,1046,2634,2867,283,1108,1601,2503,121,11,1]),(2516,[2517,2941,2757,346,1051,2578,1012,1331,11,1]),(3041,[2366,92,1331,11,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime127,by simp⟩
  · decide +kernel
theorem prime271 : Nat.Prime 271 := by
  apply lucas_by_trace (a:=6) (fs:=[2,3,3,3,5]) (top:=[270,172,173,138,229,212,36,6,1])
    (ts:=[(270,[172,173,138,229,212,36,6,1]),(242,[243,110,142,188,36,6,1]),(10,[84,234,44,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime3,prime3,prime5,by simp⟩
  · decide +kernel
theorem prime3253 : Nat.Prime 3253 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,271]) (top:=[3252,1598,827,1667,1622,856,2990,843,64,8,2,1])
    (ts:=[(3252,[1598,827,1667,1622,856,2990,843,64,8,2,1]),(1813,[1814,1249,894,1662,985,476,256,16,4,2,1]),(843,[64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime271,by simp⟩
  · decide +kernel
theorem prime3301 : Nat.Prime 3301 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,5,5,11]) (top:=[3300,2089,80,1061,3042,1687,985,605,442,216,6,1])
    (ts:=[(3300,[2089,80,1061,3042,1687,985,605,442,216,6,1]),(1726,[1727,2379,93,2102,1032,555,2708,1296,36,6,1]),(3217,[1825,486,3292,335,1044,1759,1174,36,6,1]),(2906,[888,2416,1745,29,3044,1296,36,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime5,prime11,by simp⟩
  · decide +kernel
theorem prime3361 : Nat.Prime 3361 := by
  apply lucas_by_trace (a:=22) (fs:=[2,2,2,2,2,3,5,7]) (top:=[3360,900,30,1710,1630,375,1006,248,3291,565,22,1])
    (ts:=[(3360,[900,30,1710,1630,375,1006,248,3291,565,22,1]),(2468,[2469,421,2435,470,218,603,3091,2347,484,22,1]),(200,[2541,1685,3238,380,260,399,1219,484,22,1]),(844,[1916,1628,2941,1660,2397,1821,565,22,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime3,prime5,prime7,by simp⟩
  · decide +kernel
theorem prime3389 : Nat.Prime 3389 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,7,11,11]) (top:=[3388,1344,1413,2091,2818,3264,2476,1493,729,27,3,1])
    (ts:=[(3388,[1344,1413,2091,2818,3264,2476,1493,729,27,3,1]),(883,[2874,507,13,605,3270,2187,27,3,1]),(2894,[2518,3022,886,528,2738,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime7,prime11,prime11,by simp⟩
  · decide +kernel
theorem prime3457 : Nat.Prime 3457 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,2,2,2,2,3,3,3]) (top:=[3456,2749,1741,2907,3176,1212,540,3279,111,343,7,1])
    (ts:=[(3456,[2749,1741,2907,3176,1212,540,3279,111,343,7,1]),(722,[723,2997,3100,2955,641,2116,46,2401,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime3,prime3,prime3,by simp⟩
  · decide +kernel
theorem prime3541 : Nat.Prime 3541 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,3,5,59]) (top:=[3540,852,2467,452,3074,3336,50,1980,796,343,7,1])
    (ts:=[(3540,[852,2467,452,3074,3336,50,1980,796,343,7,1]),(59,[60,2847,3216,1824,845,3083,371,2401,49,7,1]),(2160,[623,3325,3005,2293,1593,474,2643,49,7,1]),(3499,[2986,1413,2031,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime59,by simp⟩
  · decide +kernel
theorem prime179 : Nat.Prime 179 := by
  apply lucas_by_trace (a:=2) (fs:=[2,89]) (top:=[178,39,155,79,32,4,2,1])
    (ts:=[(178,[39,155,79,32,4,2,1]),(4,[2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime89,by simp⟩
  · decide +kernel
theorem prime3581 : Nat.Prime 3581 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,5,179]) (top:=[3580,364,1973,2668,502,1241,1848,1030,64,8,2,1])
    (ts:=[(3580,[364,1973,2668,502,1241,1848,1030,64,8,2,1]),(2219,[2540,2813,2210,2216,953,2048,32,4,2,1]),(2924,[1024,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime179,by simp⟩
  · decide +kernel
theorem prime3701 : Nat.Prime 3701 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,5,5,37]) (top:=[3700,2422,3062,2753,1215,2148,1926,1580,128,8,2,1])
    (ts:=[(3700,[2422,3062,2753,1215,2148,1926,1580,128,8,2,1]),(391,[2081,1019,3064,2625,2142,2048,32,4,2,1]),(3473,[1289,1166,395,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime5,prime37,by simp⟩
  · decide +kernel
theorem prime3709 : Nat.Prime 3709 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,103]) (top:=[3708,1609,2904,671,1114,1295,290,1548,128,8,2,1])
    (ts:=[(3708,[1609,2904,671,1114,1295,290,1548,128,8,2,1]),(498,[499,3571,624,221,240,1319,512,16,4,2,1]),(60,[2514,512,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime103,by simp⟩
  · decide +kernel
theorem prime311 : Nat.Prime 311 := by
  apply lucas_by_trace (a:=17) (fs:=[2,5,31]) (top:=[310,217,84,153,308,173,289,17,1])
    (ts:=[(310,[217,84,153,308,173,289,17,1]),(36,[305,222,297,248,17,1]),(260,[142,289,17,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime5,prime31,by simp⟩
  · decide +kernel
theorem prime3733 : Nat.Prime 3733 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,311]) (top:=[3732,851,426,540,1188,3243,2051,1452,128,8,2,1])
    (ts:=[(3732,[851,426,540,1188,3243,2051,1452,128,8,2,1]),(948,[949,3313,3572,207,1139,1668,512,16,4,2,1]),(363,[64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime311,by simp⟩
  · decide +kernel
theorem prime3793 : Nat.Prime 3793 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,2,3,79]) (top:=[3792,803,916,141,48,2507,2269,2089,2265,125,5,1])
    (ts:=[(3792,[803,916,141,48,2507,2269,2089,2265,125,5,1]),(1068,[1069,3407,3260,1423,1594,372,3523,625,25,5,1]),(2022,[1842,387,453,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime79,by simp⟩
  · decide +kernel
theorem prime3917 : Nat.Prime 3917 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,11,89]) (top:=[3916,3082,417,78,3052,1308,2033,1432,128,8,2,1])
    (ts:=[(3916,[3082,417,78,3052,1308,2033,1432,128,8,2,1]),(2650,[1365,2818,2421,3114,2048,32,4,2,1]),(2421,[3114,2048,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime11,prime89,by simp⟩
  · decide +kernel
theorem prime4049 : Nat.Prime 4049 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,11,23]) (top:=[4048,884,3384,2168,3830,246,2668,3300,2187,27,3,1])
    (ts:=[(4048,[884,3384,2168,3830,246,2668,3300,2187,27,3,1]),(920,[978,1393,1874,1297,3040,243,9,3,1]),(3453,[817,1108,1782,3040,243,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime11,prime23,by simp⟩
  · decide +kernel
theorem prime1033 : Nat.Prime 1033 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,3,43]) (top:=[1032,678,802,868,460,75,151,625,25,5,1])
    (ts:=[(1032,[678,802,868,460,75,151,625,25,5,1]),(837,[838,664,135,917,676,26,25,5,1]),(995,[372,130,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime43,by simp⟩
  · decide +kernel
theorem prime4133 : Nat.Prime 4133 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,1033]) (top:=[4132,3400,366,1563,268,538,3292,3541,256,16,4,2,1])
    (ts:=[(4132,[3400,366,1563,268,538,3292,3541,256,16,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime1033,by simp⟩
  · decide +kernel
theorem prime4297 : Nat.Prime 4297 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,3,179]) (top:=[4296,1972,1008,3342,775,2516,4193,2615,3895,625,25,5,1])
    (ts:=[(4296,[1972,1008,3342,775,2516,4193,2615,3895,625,25,5,1]),(1410,[1411,3936,3092,3228,848,3499,1314,3125,25,5,1]),(1535,[2273,2734,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime179,by simp⟩
  · decide +kernel
theorem prime4421 : Nat.Prime 4421 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,5,13,17]) (top:=[4420,3469,3141,3383,3532,2957,1415,2753,2140,81,9,3,1])
    (ts:=[(4420,[3469,3141,3383,3532,2957,1415,2753,2140,81,9,3,1]),(301,[2248,2670,2029,3904,1727,2763,729,27,3,1]),(4125,[719,520,4136,1943,1576,243,9,3,1]),(1290,[4026,3093,4087,3865,2140,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime13,prime17,by simp⟩
  · decide +kernel
theorem prime4561 : Nat.Prime 4561 := by
  apply lucas_by_trace (a:=11) (fs:=[2,2,2,2,3,5,19]) (top:=[4560,2356,3955,3340,427,1879,2752,1113,1003,958,121,11,1])
    (ts:=[(4560,[2356,3955,3340,427,1879,2752,1113,1003,958,121,11,1]),(4317,[4318,178,1739,3881,3400,4288,3181,1416,121,11,1]),(1439,[2196,2588,2679,530,1117,1303,2579,1331,11,1]),(2614,[4076,3036,2888,650,2579,1331,11,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime5,prime19,by simp⟩
  · decide +kernel
theorem prime4597 : Nat.Prime 4597 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,3,383]) (top:=[4596,2129,2204,2487,852,454,3977,3045,4477,625,25,5,1])
    (ts:=[(4596,[2129,2204,2487,852,454,3977,3045,4477,625,25,5,1]),(377,[378,1842,1838,2826,1345,3772,3388,3125,25,5,1]),(3149,[1834,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime383,by simp⟩
  · decide +kernel
theorem prime4657 : Nat.Prime 4657 := by
  apply lucas_by_trace (a:=15) (fs:=[2,2,2,2,3,97]) (top:=[4656,1912,867,2455,240,4,4655,679,1341,4055,225,15,1])
    (ts:=[(4656,[1912,867,2455,240,4,4655,679,1341,4055,225,15,1]),(967,[968,4582,361,4638,1458,543,3928,4260,3375,15,1]),(1458,[543,3928,4260,3375,15,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime97,by simp⟩
  · decide +kernel
theorem prime4789 : Nat.Prime 4789 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,7,19]) (top:=[4788,3308,4049,1453,806,2834,2785,3538,512,16,4,2,1])
    (ts:=[(4788,[3308,4049,1453,806,2834,2785,3538,512,16,4,2,1]),(3109,[3110,2200,1001,2888,4751,1349,4096,64,8,2,1]),(4472,[3178,1245,4553,2918,4359,1024,32,4,2,1]),(4384,[484,4767,268,4034,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime7,prime19,by simp⟩
  · decide +kernel
theorem prime5101 : Nat.Prime 5101 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,5,5,17]) (top:=[5100,5000,1218,558,2769,4527,2294,1543,3221,1296,36,6,1])
    (ts:=[(5100,[5000,1218,558,2769,4527,2294,1543,3221,1296,36,6,1]),(3486,[3487,117,272,2290,2721,3871,1798,747,216,6,1]),(4646,[1309,998,1283,4938,4996,3516,4482,216,6,1]),(3999,[1054,464,3181,4508,3221,1296,36,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime5,prime17,by simp⟩
  · decide +kernel
theorem prime659 : Nat.Prime 659 := by
  apply lucas_by_trace (a:=2) (fs:=[2,7,47]) (top:=[658,368,211,492,107,365,32,4,2,1])
    (ts:=[(658,[368,211,492,107,365,32,4,2,1]),(307,[515,197,71,32,4,2,1]),(568,[128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime7,prime47,by simp⟩
  · decide +kernel
theorem prime5273 : Nat.Prime 5273 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,659]) (top:=[5272,944,1539,4895,2092,2071,4295,2605,1046,243,9,3,1])
    (ts:=[(5272,[944,1539,4895,2092,2071,4295,2605,1046,243,9,3,1]),(1288,[81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime659,by simp⟩
  · decide +kernel
theorem prime5573 : Nat.Prime 5573 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,7,199]) (top:=[5572,3556,4565,844,2960,4955,166,1704,1024,32,4,2,1])
    (ts:=[(5572,[3556,4565,844,2960,4955,166,1704,1024,32,4,2,1]),(159,[4971,4400,4387,5051,2486,4096,64,8,2,1]),(765,[5238,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime7,prime199,by simp⟩
  · decide +kernel
theorem prime5641 : Nat.Prime 5641 := by
  apply lucas_by_trace (a:=14) (fs:=[2,2,2,3,5,47]) (top:=[5640,1429,5058,2963,4253,4273,2827,3721,5580,1929,196,14,1])
    (ts:=[(5640,[1429,5058,2963,4253,4273,2827,3721,5580,1929,196,14,1]),(3596,[3597,267,526,4971,717,2087,1846,137,2744,14,1]),(781,[2909,753,4264,2551,2291,5447,1918,4570,196,14,1]),(486,[5148,1013,3280,137,2744,14,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime47,by simp⟩
  · decide +kernel
theorem prime5717 : Nat.Prime 5717 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,1429]) (top:=[5716,3301,1651,2914,3840,4005,3399,3743,2048,32,4,2,1])
    (ts:=[(5716,[3301,1651,2914,3840,4005,3399,3743,2048,32,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime1429,by simp⟩
  · decide +kernel
theorem prime6029 : Nat.Prime 6029 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,11,137]) (top:=[6028,1801,901,2884,4327,4968,5219,2269,2048,32,4,2,1])
    (ts:=[(6028,[1801,901,2884,4327,4968,5219,2269,2048,32,4,2,1]),(1726,[4275,1713,1746,4582,4463,256,16,4,2,1]),(1406,[4149,2048,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime11,prime137,by simp⟩
  · decide +kernel
theorem prime503 : Nat.Prime 503 := by
  apply lucas_by_trace (a:=5) (fs:=[2,251]) (top:=[502,65,458,31,238,160,125,5,1])
    (ts:=[(502,[65,458,31,238,160,125,5,1]),(25,[5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime251,by simp⟩
  · decide +kernel
theorem prime6037 : Nat.Prime 6037 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,3,503]) (top:=[6036,2652,4944,4112,1548,3426,3924,2680,869,3125,25,5,1])
    (ts:=[(6036,[2652,4944,4112,1548,3426,3924,2680,869,3125,25,5,1]),(5527,[5528,232,854,148,4538,4867,5832,5681,125,5,1]),(4345,[3551,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime503,by simp⟩
  · decide +kernel
theorem prime6053 : Nat.Prime 6053 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,17,89]) (top:=[6052,3221,4442,1530,2176,562,4386,5203,2048,32,4,2,1])
    (ts:=[(6052,[3221,4442,1530,2176,562,4386,5203,2048,32,4,2,1]),(1207,[1136,4179,5088,5628,2048,32,4,2,1]),(137,[2464,3959,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime17,prime89,by simp⟩
  · decide +kernel
theorem prime6257 : Nat.Prime 6257 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,17,23]) (top:=[6256,1584,1062,1695,4300,5069,3591,534,5853,729,27,3,1])
    (ts:=[(6256,[1584,1062,1695,4300,5069,3591,534,5853,729,27,3,1]),(4755,[3809,2776,399,178,1951,243,9,3,1]),(225,[15,4903,3143,1940,304,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime17,prime23,by simp⟩
  · decide +kernel
theorem prime523 : Nat.Prime 523 := by
  apply lucas_by_trace (a:=2) (fs:=[2,3,3,29]) (top:=[522,28,282,294,161,256,16,4,2,1])
    (ts:=[(522,[28,282,294,161,256,16,4,2,1]),(462,[463,139,445,501,32,4,2,1]),(121,[512,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime3,prime29,by simp⟩
  · decide +kernel
theorem prime6277 : Nat.Prime 6277 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,523]) (top:=[6276,1033,517,3589,4562,4834,4076,5072,4096,64,8,2,1])
    (ts:=[(6276,[1033,517,3589,4562,4834,4076,5072,4096,64,8,2,1]),(2308,[2309,1096,1186,3185,724,5370,2766,256,16,4,2,1]),(4096,[64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime523,by simp⟩
  · decide +kernel
theorem prime6701 : Nat.Prime 6701 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,5,5,67]) (top:=[6700,1721,861,2262,3544,3098,5195,5050,1491,64,8,2,1])
    (ts:=[(6700,[1721,861,2262,3544,3098,5195,5050,1491,64,8,2,1]),(4696,[6398,3612,5902,4019,3906,3220,1024,32,4,2,1]),(6057,[2974,2525,4096,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime5,prime67,by simp⟩
  · decide +kernel
theorem prime283 : Nat.Prime 283 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,47]) (top:=[282,159,190,188,52,81,9,3,1])
    (ts:=[(282,[159,190,188,52,81,9,3,1]),(238,[239,80,272,243,9,3,1]),(163,[27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime47,by simp⟩
  · decide +kernel
theorem prime6793 : Nat.Prime 6793 := by
  apply lucas_by_trace (a:=10) (fs:=[2,2,2,3,283]) (top:=[6792,709,5835,1730,1527,969,1043,3938,652,1429,1000,10,1])
    (ts:=[(6792,[709,5835,1730,1527,969,1043,3938,652,1429,1000,10,1]),(1168,[1169,634,3920,5875,3181,6077,5513,247,3207,100,10,1]),(2349,[4141,1429,1000,10,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime283,by simp⟩
  · decide +kernel
theorem prime6829 : Nat.Prime 6829 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,569]) (top:=[6828,1596,2616,5127,2498,322,855,281,1363,64,8,2,1])
    (ts:=[(6828,[1596,2616,5127,2498,322,855,281,1363,64,8,2,1]),(734,[735,3124,2283,4525,5340,463,1321,256,16,4,2,1]),(4096,[64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime569,by simp⟩
  · decide +kernel
theorem prime7333 : Nat.Prime 7333 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,13,47]) (top:=[7332,2909,3726,3934,837,2335,1091,3330,932,1282,216,6,1])
    (ts:=[(7332,[2909,3726,3934,837,2335,1091,3330,932,1282,216,6,1]),(4270,[4271,672,2559,3523,3525,6876,2228,2154,1296,36,6,1]),(1219,[1774,5317,3254,1254,3321,359,1296,36,6,1]),(4682,[2239,4591,2228,2154,1296,36,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime13,prime47,by simp⟩
  · decide +kernel
theorem prime7537 : Nat.Prime 7537 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,2,3,157]) (top:=[7536,6488,3860,4434,2230,1830,4545,5326,268,2010,343,7,1])
    (ts:=[(7536,[6488,3860,4434,2230,1830,4545,5326,268,2010,343,7,1]),(1962,[1963,537,1916,199,4897,5909,4687,509,2401,49,7,1]),(418,[5222,1236,4594,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime157,by simp⟩
  · decide +kernel
theorem prime2029 : Nat.Prime 2029 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,13,13]) (top:=[2028,992,518,1927,1454,193,304,128,8,2,1])
    (ts:=[(2028,[992,518,1927,1454,193,304,128,8,2,1]),(975,[976,633,706,1638,1195,1024,32,4,2,1]),(302,[1723,712,806,512,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime13,prime13,by simp⟩
  · decide +kernel
theorem prime8117 : Nat.Prime 8117 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,2029]) (top:=[8116,6384,866,5804,7691,6704,335,1426,300,128,8,2,1])
    (ts:=[(8116,[6384,866,5804,7691,6704,335,1426,300,128,8,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2029,by simp⟩
  · decide +kernel
theorem prime8389 : Nat.Prime 8389 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,3,233]) (top:=[8388,3449,2191,1837,2081,5798,1079,2095,979,1816,1296,36,6,1])
    (ts:=[(8388,[3449,2191,1837,2081,5798,1079,2095,979,1816,1296,36,6,1]),(691,[692,7606,5922,5295,539,6658,3881,6653,7776,36,6,1]),(5473,[1688,2507,1296,36,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime233,by simp⟩
  · decide +kernel
theorem prime8501 : Nat.Prime 8501 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,5,5,5,17]) (top:=[8500,4020,2793,2433,6107,5628,7737,2710,2981,1123,2401,49,7,1])
    (ts:=[(8500,[4020,2793,2433,6107,5628,7737,2710,2981,1123,2401,49,7,1]),(3215,[6691,7709,5038,3056,337,191,2041,7136,343,7,1]),(6735,[3579,3979,5346,5260,6498,7447,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime5,prime5,prime17,by simp⟩
  · decide +kernel
theorem prime8941 : Nat.Prime 8941 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,5,149]) (top:=[8940,3080,4282,1810,3284,1343,8043,6127,1664,7649,1296,36,6,1])
    (ts:=[(8940,[3080,4282,1810,3284,1343,8043,6127,1664,7649,1296,36,6,1]),(1640,[1641,465,5643,4310,843,7235,881,7040,7776,36,6,1]),(7924,[7968,3918,501,3031,1173,6269,3092,1951,216,6,1]),(1428,[4013,4020,2765,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime149,by simp⟩
  · decide +kernel
theorem prime9277 : Nat.Prime 9277 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,3,773]) (top:=[9276,8389,5938,1694,5472,6378,2319,444,5083,4955,625,25,5,1])
    (ts:=[(9276,[8389,5938,1694,5472,6378,2319,444,5083,4955,625,25,5,1]),(8675,[8676,3490,2410,3111,4269,4389,1478,7093,6348,125,5,1]),(7093,[6348,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime773,by simp⟩
  · decide +kernel
theorem prime9377 : Nat.Prime 9377 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,2,293]) (top:=[9376,6529,7561,5533,1587,9354,5593,5548,357,929,81,9,3,1])
    (ts:=[(9376,[6529,7561,5533,1587,9354,5593,5548,357,929,81,9,3,1]),(5741,[6291,6561,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime293,by simp⟩
  · decide +kernel
theorem prime10181 : Nat.Prime 10181 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,5,509]) (top:=[10180,1500,4340,4691,6942,3203,1461,7335,5057,512,16,4,2,1])
    (ts:=[(10180,[1500,4340,4691,6942,3203,1461,7335,5057,512,16,4,2,1]),(4019,[7866,5234,8398,9114,6793,5318,2225,128,8,2,1]),(10114,[1024,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime509,by simp⟩
  · decide +kernel
theorem prime10193 : Nat.Prime 10193 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,7,7,13]) (top:=[10192,5464,2934,3604,5850,2162,5271,486,4642,9490,81,9,3,1])
    (ts:=[(10192,[5464,2934,3604,5850,2162,5271,486,4642,9490,81,9,3,1]),(5027,[1099,7384,4188,5637,7732,3018,3866,243,9,3,1]),(8114,[5711,4625,4782,4519,6776,1405,729,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime7,prime7,prime13,by simp⟩
  · decide +kernel
theorem prime10301 : Nat.Prime 10301 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,5,5,103]) (top:=[10300,1020,5661,6809,5256,9245,1572,8038,8175,1024,32,4,2,1])
    (ts:=[(10300,[1020,5661,6809,5256,9245,1572,8038,8175,1024,32,4,2,1]),(2927,[7300,1760,2878,7794,9136,6550,3730,256,16,4,2,1]),(5753,[413,4075,4096,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime5,prime103,by simp⟩
  · decide +kernel
theorem prime1289 : Nat.Prime 1289 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,2,7,23]) (top:=[1288,810,792,928,1211,50,475,42,36,6,1])
    (ts:=[(1288,[810,792,928,1211,50,475,42,36,6,1]),(1085,[1210,968,488,272,42,36,6,1]),(916,[1161,747,223,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime7,prime23,by simp⟩
  · decide +kernel
theorem prime10313 : Nat.Prime 10313 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,1289]) (top:=[10312,1681,10272,4859,8206,8892,5699,853,353,7484,243,9,3,1])
    (ts:=[(10312,[1681,10272,4859,8206,8892,5699,853,353,7484,243,9,3,1]),(6561,[81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime1289,by simp⟩
  · decide +kernel
theorem prime10357 : Nat.Prime 10357 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,863]) (top:=[10356,4517,8098,3813,2284,4666,3067,6877,2519,1024,32,4,2,1])
    (ts:=[(10356,[4517,8098,3813,2284,4666,3067,6877,2519,1024,32,4,2,1]),(6550,[6551,3599,2362,7409,2227,4661,5861,8192,64,8,2,1]),(4096,[64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime863,by simp⟩
  · decide +kernel
theorem prime10453 : Nat.Prime 10453 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,3,13,67]) (top:=[10452,7481,9581,500,10,560,4992,6121,10105,2523,3125,25,5,1])
    (ts:=[(10452,[7481,9581,500,10,560,4992,6121,10105,2523,3125,25,5,1]),(10182,[10183,9922,3860,4712,6349,2547,753,1785,5172,125,5,1]),(2424,[4147,3312,1687,4202,10065,357,5172,125,5,1]),(4697,[5141,7496,2021,8867,625,25,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime13,prime67,by simp⟩
  · decide +kernel
theorem prime10909 : Nat.Prime 10909 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,3,101]) (top:=[10908,2060,6485,10049,3486,7737,290,1797,2624,1024,32,4,2,1])
    (ts:=[(10908,[2060,6485,10049,3486,7737,290,1797,2624,1024,32,4,2,1]),(9267,[9268,730,3969,63,7328,9566,8602,5475,128,8,2,1]),(229,[7846,4301,8192,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime3,prime101,by simp⟩
  · decide +kernel
theorem prime11117 : Nat.Prime 11117 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,7,397]) (top:=[11116,4008,8895,6337,1715,10572,121,11,1042,3464,243,9,3,1])
    (ts:=[(11116,[4008,8895,6337,1715,10572,121,11,1042,3464,243,9,3,1]),(6165,[2243,2568,3056,10899,8019,5900,8942,729,27,3,1]),(10986,[2659,2187,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime7,prime397,by simp⟩
  · decide +kernel
theorem prime11173 : Nat.Prime 11173 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,3,7,7,19]) (top:=[11172,3456,1071,9348,1694,3350,10125,11128,805,423,3125,25,5,1])
    (ts:=[(11172,[3456,1071,9348,1694,3350,10125,11128,805,423,3125,25,5,1]),(7135,[7136,251,8729,11004,236,677,213,7396,11087,125,5,1]),(4300,[2590,8402,10527,1016,774,68,10575,4452,125,5,1]),(6477,[10248,5324,7940,4028,8051,9023,625,25,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime7,prime7,prime19,by simp⟩
  · decide +kernel
theorem prime11257 : Nat.Prime 11257 := by
  apply lucas_by_trace (a:=10) (fs:=[2,2,2,3,7,67]) (top:=[11256,10716,2827,3225,5770,3272,6035,2430,7156,1648,9944,100,10,1])
    (ts:=[(11256,[10716,2827,3225,5770,3272,6035,2430,7156,1648,9944,100,10,1]),(6935,[6936,3254,544,6607,2928,7352,7162,11009,3784,1000,10,1]),(3986,[5974,6546,10466,7930,9408,10508,7202,9384,1000,10,1]),(7450,[2764,243,7156,1648,9944,100,10,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime7,prime67,by simp⟩
  · decide +kernel
theorem prime11393 : Nat.Prime 11393 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,2,2,2,89]) (top:=[11392,10176,4292,5612,7007,7693,2967,10204,9514,6252,243,9,3,1])
    (ts:=[(11392,[10176,4292,5612,7007,7693,2967,10204,9514,6252,243,9,3,1]),(9675,[6452,3356,3967,6561,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime89,by simp⟩
  · decide +kernel
theorem prime12281 : Nat.Prime 12281 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,5,307]) (top:=[12280,5521,3566,8955,6604,514,4476,5147,4829,5213,243,9,3,1])
    (ts:=[(12280,[5521,3566,8955,6604,514,4476,5147,4829,5213,243,9,3,1]),(9524,[2470,5967,5242,5151,4223,8464,12189,7402,81,9,3,1]),(2490,[12005,9925,243,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime5,prime307,by simp⟩
  · decide +kernel
theorem prime13633 : Nat.Prime 13633 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,2,2,2,3,71]) (top:=[13632,11564,9717,3872,2734,7417,12542,3968,5778,4305,1992,125,5,1])
    (ts:=[(13632,[11564,9717,3872,2734,7417,12542,3968,5778,4305,1992,125,5,1]),(10590,[10591,2479,8363,7046,11447,11715,4244,4924,8901,625,25,5,1]),(13060,[285,2200,5139,861,1992,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime3,prime71,by simp⟩
  · decide +kernel
theorem prime13781 : Nat.Prime 13781 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,5,13,53]) (top:=[13780,6389,1950,5475,2624,3362,10521,8349,787,8625,7401,343,7,1])
    (ts:=[(13780,[6389,1950,5475,2624,3362,10521,8349,787,8625,7401,343,7,1]),(10046,[3591,8979,11076,12101,10387,1655,1617,6092,3026,49,7,1]),(4111,[2259,10037,11476,4400,7911,9241,4343,2401,49,7,1]),(11867,[11484,4566,9005,9241,4343,2401,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime13,prime53,by simp⟩
  · decide +kernel
theorem prime14389 : Nat.Prime 14389 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,11,109]) (top:=[14388,5208,9799,8852,9986,6201,6468,3064,8661,1995,128,8,2,1])
    (ts:=[(14388,[5208,9799,8852,9986,6201,6468,3064,8661,1995,128,8,2,1]),(13956,[13957,10380,2370,524,10307,847,2620,3142,512,16,4,2,1]),(3443,[4812,5829,584,7693,6571,12568,1024,32,4,2,1]),(6363,[734,3761,7980,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime11,prime109,by simp⟩
  · decide +kernel
theorem prime14437 : Nat.Prime 14437 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,3,3,401]) (top:=[14436,5333,12594,7730,14047,8845,10907,11209,9940,14009,5940,125,5,1])
    (ts:=[(14436,[5333,12594,7730,14047,8845,10907,11209,9940,14009,5940,125,5,1]),(9952,[9953,10833,12711,13332,1189,7402,7809,6803,4130,625,25,5,1]),(10224,[6803,4130,625,25,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime401,by simp⟩
  · decide +kernel
theorem prime14717 : Nat.Prime 14717 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,13,283]) (top:=[14716,13468,14093,883,4540,4164,9953,10357,12093,1667,128,8,2,1])
    (ts:=[(14716,[13468,14093,883,4540,4164,9953,10357,12093,1667,128,8,2,1]),(1293,[2112,11755,10360,1039,2619,13336,256,16,4,2,1]),(3543,[14061,8192,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime13,prime283,by simp⟩
  · decide +kernel
theorem prime15013 : Nat.Prime 15013 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,3,139]) (top:=[15012,3181,1591,9720,1329,4009,10397,8525,6032,1371,128,8,2,1])
    (ts:=[(15012,[3181,1591,9720,1329,4009,10397,8525,6032,1371,128,8,2,1]),(4963,[4964,6373,4078,6672,7888,9888,6425,13846,512,16,4,2,1]),(10547,[7101,1508,8192,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime3,prime139,by simp⟩
  · decide +kernel
theorem prime16033 : Nat.Prime 16033 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,2,2,3,167]) (top:=[16032,9584,12267,4512,262,3530,3633,6121,11148,13199,13993,125,5,1])
    (ts:=[(16032,[9584,12267,4512,262,3530,3633,6121,11148,13199,13993,125,5,1]),(9096,[9097,11390,12629,4558,13817,13557,7098,9999,1528,3125,25,5,1]),(9401,[13912,12538,6134,15625,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime3,prime167,by simp⟩
  · decide +kernel
theorem prime16057 : Nat.Prime 16057 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,3,223]) (top:=[16056,3461,12554,11859,3166,14488,5367,7608,9167,9439,4636,343,7,1])
    (ts:=[(16056,[3461,12554,11859,3166,14488,5367,7608,9167,9439,4636,343,7,1]),(4688,[4689,8459,10193,5636,1898,6691,4919,14170,505,750,49,7,1]),(4417,[2854,10120,2366,2401,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime3,prime223,by simp⟩
  · decide +kernel
theorem prime16381 : Nat.Prime 16381 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,5,7,13]) (top:=[16380,16200,16291,14732,12534,13188,6604,10368,72,6,128,8,2,1])
    (ts:=[(16380,[16200,16291,14732,12534,13188,6604,10368,72,6,128,8,2,1]),(3393,[3394,8036,13996,10001,12615,1458,27,384,1024,32,4,2,1]),(6303,[8743,15830,5559,9457,2230,13824,6144,4096,64,8,2,1]),(3745,[7989,15098,13175,11506,1944,2304,48,512,16,4,2,1]),(1510,[1349,6265,8410,13065,2051,96,512,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime5,prime7,prime13,by simp⟩
  · decide +kernel
theorem prime16993 : Nat.Prime 16993 := by
  apply lucas_by_trace (a:=10) (fs:=[2,2,2,2,2,3,3,59]) (top:=[16992,11172,11692,4183,15932,593,10807,2702,1210,16982,13188,10000,100,10,1])
    (ts:=[(16992,[11172,11692,4183,15932,593,10807,2702,1210,16982,13188,10000,100,10,1]),(16080,[16081,4236,11877,12631,7180,14482,16427,11464,1432,15035,100,10,1]),(9520,[989,11042,3497,15893,12929,10000,100,10,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime3,prime3,prime59,by simp⟩
  · decide +kernel
theorem prime2129 : Nat.Prime 2129 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,7,19]) (top:=[2128,372,846,1541,1179,581,470,174,81,9,3,1])
    (ts:=[(2128,[372,846,1541,1179,581,470,174,81,9,3,1]),(1789,[425,471,669,2045,522,81,9,3,1]),(947,[429,861,1235,58,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime7,prime19,by simp⟩
  · decide +kernel
theorem prime17033 : Nat.Prime 17033 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2129]) (top:=[17032,761,8665,6649,512,16771,8060,9762,3734,4330,6561,81,9,3,1])
    (ts:=[(17032,[761,8665,6649,512,16771,8060,9762,3734,4330,6561,81,9,3,1]),(6561,[81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2129,by simp⟩
  · decide +kernel
theorem prime17189 : Nat.Prime 17189 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,4297]) (top:=[17188,3041,15668,1724,9534,1937,12632,2247,6866,13969,256,16,4,2,1])
    (ts:=[(17188,[3041,15668,1724,9534,1937,12632,2247,6866,13969,256,16,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime4297,by simp⟩
  · decide +kernel
theorem prime1087 : Nat.Prime 1087 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,181]) (top:=[1086,553,798,705,915,434,39,81,9,3,1])
    (ts:=[(1086,[553,798,705,915,434,39,81,9,3,1]),(829,[830,277,152,69,1053,243,9,3,1]),(729,[27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime181,by simp⟩
  · decide +kernel
theorem prime17393 : Nat.Prime 17393 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,1087]) (top:=[17392,769,9480,4305,13921,15373,14581,8574,17040,16439,6561,81,9,3,1])
    (ts:=[(17392,[769,9480,4305,13921,15373,14581,8574,17040,16439,6561,81,9,3,1]),(16439,[6561,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime1087,by simp⟩
  · decide +kernel
theorem prime18749 : Nat.Prime 18749 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,43,109]) (top:=[18748,433,18532,10013,13245,986,13407,7681,4470,18407,512,16,4,2,1])
    (ts:=[(18748,[433,18532,10013,13245,986,13407,7681,4470,18407,512,16,4,2,1]),(14376,[14204,4651,8678,12386,8192,64,8,2,1]),(8979,[1108,9690,16013,1024,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime43,prime109,by simp⟩
  · decide +kernel
theorem prime727 : Nat.Prime 727 := by
  apply lucas_by_trace (a:=5) (fs:=[2,3,11,11]) (top:=[726,248,453,426,431,624,217,25,5,1])
    (ts:=[(726,[248,453,426,431,624,217,25,5,1]),(445,[446,144,715,328,336,125,5,1]),(662,[681,186,226,625,25,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime11,prime11,by simp⟩
  · decide +kernel
theorem prime20357 : Nat.Prime 20357 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,7,727]) (top:=[20356,6229,3115,5603,17316,11126,15509,5152,5422,15363,512,16,4,2,1])
    (ts:=[(20356,[6229,3115,5603,17316,11126,15509,5152,5422,15363,512,16,4,2,1]),(1901,[380,17388,4173,10798,6370,939,762,2048,32,4,2,1]),(8054,[16384,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime7,prime727,by simp⟩
  · decide +kernel
theorem prime22073 : Nat.Prime 22073 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,31,89]) (top:=[22072,13572,7419,20271,6155,16066,19471,4925,16034,2649,14903,243,9,3,1])
    (ts:=[(22072,[13572,7419,20271,6155,16066,19471,4925,16034,2649,14903,243,9,3,1]),(51,[7757,1420,537,3956,7947,563,243,9,3,1]),(10715,[4320,10434,11523,1457,2187,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime31,prime89,by simp⟩
  · decide +kernel
theorem prime5527 : Nat.Prime 5527 := by
  apply lucas_by_trace (a:=5) (fs:=[2,3,3,307]) (top:=[5526,3669,1097,3203,722,586,3411,2964,4943,3125,25,5,1])
    (ts:=[(5526,[3669,1097,3203,722,586,3411,2964,4943,3125,25,5,1]),(876,[877,2670,3269,3609,2547,3308,5309,747,125,5,1]),(1925,[2094,625,25,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime3,prime307,by simp⟩
  · decide +kernel
theorem prime22109 : Nat.Prime 22109 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,5527]) (top:=[22108,16128,19119,11118,14637,4720,15935,10908,1266,18906,1024,32,4,2,1])
    (ts:=[(22108,[16128,19119,11118,14637,4720,15935,10908,1266,18906,1024,32,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5527,by simp⟩
  · decide +kernel
theorem prime1871 : Nat.Prime 1871 := by
  apply lucas_by_trace (a:=14) (fs:=[2,5,11,17]) (top:=[1870,1631,511,675,1498,1076,722,1364,873,14,1])
    (ts:=[(1870,[1631,511,675,1498,1076,722,1364,873,14,1]),(932,[1680,1405,1692,653,198,847,196,14,1]),(1838,[1007,430,662,816,847,196,14,1]),(81,[1862,1151,1388,632,873,14,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime5,prime11,prime17,by simp⟩
  · decide +kernel
theorem prime22453 : Nat.Prime 22453 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,3,1871]) (top:=[22452,21164,12072,19737,21118,19285,19841,11202,16957,8385,21023,3125,25,5,1])
    (ts:=[(22452,[21164,12072,19737,21118,19285,19841,11202,16957,8385,21023,3125,25,5,1]),(17910,[17911,4306,4216,4401,19499,7820,13497,14344,4370,10766,125,5,1]),(9156,[15625,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime1871,by simp⟩
  · decide +kernel
theorem prime1933 : Nat.Prime 1933 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,3,7,23]) (top:=[1932,1335,1557,744,762,1852,417,805,125,5,1])
    (ts:=[(1932,[1335,1557,744,762,1852,417,805,125,5,1]),(1341,[1342,1656,1083,836,283,109,1192,25,5,1]),(1812,[1154,761,1566,760,159,625,25,5,1]),(325,[1570,1415,109,1192,25,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime7,prime23,by simp⟩
  · decide +kernel
theorem prime23197 : Nat.Prime 23197 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,1933]) (top:=[23196,7121,19636,15959,5739,21015,6422,14569,16517,18844,2048,32,4,2,1])
    (ts:=[(23196,[7121,19636,15959,5739,21015,6422,14569,16517,18844,2048,32,4,2,1]),(12022,[12023,11465,3415,4712,2763,4953,19849,22285,9571,128,8,2,1]),(4096,[64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime1933,by simp⟩
  · decide +kernel
theorem prime23857 : Nat.Prime 23857 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,2,3,7,71]) (top:=[23856,18140,4030,16809,7724,3235,10358,21788,5112,8398,16703,3125,25,5,1])
    (ts:=[(23856,[18140,4030,16809,7724,3235,10358,21788,5112,8398,16703,3125,25,5,1]),(12877,[12878,18964,4597,2448,22028,7981,19225,11965,13866,6554,125,5,1]),(6310,[6559,12611,22497,4193,18580,8820,42,12006,15625,125,5,1]),(17678,[13496,11789,1306,10833,8112,3125,25,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime7,prime71,by simp⟩
  · decide +kernel
theorem prime3041 : Nat.Prime 3041 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,2,5,19]) (top:=[3040,774,2856,758,1880,1907,1180,769,243,9,3,1])
    (ts:=[(3040,[774,2856,758,1880,1907,1180,769,243,9,3,1]),(1046,[1563,745,2500,50,390,1437,81,9,3,1]),(1058,[1794,450,1170,1270,243,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime5,prime19,by simp⟩
  · decide +kernel
theorem prime24329 : Nat.Prime 24329 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,3041]) (top:=[24328,2081,17860,1347,2239,20595,601,13992,14317,21033,6844,243,9,3,1])
    (ts:=[(24328,[2081,17860,1347,2239,20595,601,13992,14317,21033,6844,243,9,3,1]),(6561,[81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3041,by simp⟩
  · decide +kernel
theorem prime26017 : Nat.Prime 26017 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,2,2,3,271]) (top:=[26016,22848,5775,4213,15169,7725,9389,19110,15064,15522,23114,15625,125,5,1])
    (ts:=[(26016,[22848,5775,4213,15169,7725,9389,19110,15064,15522,23114,15625,125,5,1]),(24461,[24462,12266,2883,25847,19347,10784,16407,19400,6815,370,625,25,5,1]),(19113,[8928,23918,23114,15625,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime3,prime271,by simp⟩
  · decide +kernel
theorem prime26293 : Nat.Prime 26293 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,7,313]) (top:=[26292,22560,7016,20473,9312,9842,16388,6742,12766,24091,11159,20363,216,6,1])
    (ts:=[(26292,[22560,7016,20473,9312,9842,16388,6742,12766,24091,11159,20363,216,6,1]),(6972,[6973,22699,2383,3420,11963,8426,16778,21357,5484,23157,1296,36,6,1]),(3126,[16652,4475,20608,20543,19133,23588,12145,7329,17006,216,6,1]),(6273,[19012,8154,18569,7776,36,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime7,prime313,by simp⟩
  · decide +kernel
theorem prime26669 : Nat.Prime 26669 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,59,113]) (top:=[26668,8017,4009,25766,16320,3017,8897,4643,769,9660,8192,64,8,2,1])
    (ts:=[(26668,[8017,4009,25766,16320,3017,8897,4643,769,9660,8192,64,8,2,1]),(3520,[11111,3675,12304,11971,16384,128,8,2,1]),(16670,[10924,18425,23942,16384,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime59,prime113,by simp⟩
  · decide +kernel
theorem prime26801 : Nat.Prime 26801 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,5,5,67]) (top:=[26800,3881,25264,20089,4252,10783,6284,23683,22768,26129,13064,729,27,3,1])
    (ts:=[(26800,[3881,25264,20089,4252,10783,6284,23683,22768,26129,13064,729,27,3,1]),(18041,[7249,11751,11206,24376,20540,18596,25077,1102,5447,243,9,3,1]),(10181,[5775,25439,23375,26577,22222,729,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime5,prime5,prime67,by simp⟩
  · decide +kernel
theorem prime26921 : Nat.Prime 26921 := by
  apply lucas_by_trace (a:=13) (fs:=[2,2,2,5,673]) (top:=[26920,5417,14923,7897,17478,11908,21351,18932,4787,2004,3580,7950,2197,13,1])
    (ts:=[(26920,[5417,14923,7897,17478,11908,21351,18932,4787,2004,3580,7950,2197,13,1]),(20402,[457,10125,1093,12080,5213,2702,4750,14693,8236,21320,169,13,1]),(11816,[17697,8236,21320,169,13,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime5,prime673,by simp⟩
  · decide +kernel
theorem prime419 : Nat.Prime 419 := by
  apply lucas_by_trace (a:=2) (fs:=[2,11,19]) (top:=[418,48,116,148,231,64,8,2,1])
    (ts:=[(418,[48,116,148,231,64,8,2,1]),(334,[119,93,16,4,2,1]),(114,[372,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime11,prime19,by simp⟩
  · decide +kernel
theorem prime30169 : Nat.Prime 30169 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,3,419]) (top:=[30168,26652,13867,2774,27499,25724,2055,7728,14649,23017,28832,8980,343,7,1])
    (ts:=[(30168,[26652,13867,2774,27499,25724,2055,7728,14649,23017,28832,8980,343,7,1]),(3469,[3470,12197,25520,29500,951,10242,6619,1168,4946,17654,2401,49,7,1]),(24137,[4841,17946,17654,2401,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime3,prime419,by simp⟩
  · decide +kernel
theorem prime30661 : Nat.Prime 30661 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,7,73]) (top:=[30660,5081,2541,2867,8282,4368,18028,20794,3521,27463,16384,128,8,2,1])
    (ts:=[(30660,[5081,2541,2867,8282,4368,18028,20794,3521,27463,16384,128,8,2,1]),(21744,[21745,20980,18822,8602,24962,11556,22442,5975,3051,512,16,4,2,1]),(8773,[10370,23137,973,15595,15319,12064,27211,18155,2048,32,4,2,1]),(1617,[11283,23186,1394,20284,24217,24414,20308,8428,256,16,4,2,1]),(15667,[10905,27814,12244,22596,8192,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime7,prime73,by simp⟩
  · decide +kernel
theorem prime34057 : Nat.Prime 34057 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,3,3,11,43]) (top:=[34056,941,18350,20848,2101,30483,3759,32156,22671,15778,31706,15998,625,25,5,1])
    (ts:=[(34056,[941,18350,20848,2101,30483,3759,32156,22671,15778,31706,15998,625,25,5,1]),(15509,[15510,16484,20732,14411,14847,31280,765,15964,13128,24444,3125,25,5,1]),(14330,[14646,596,11920,23840,12007,32856,21687,20049,15625,125,5,1]),(14753,[21028,17341,2367,28052,21687,20049,15625,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime3,prime11,prime43,by simp⟩
  · decide +kernel
theorem prime571 : Nat.Prime 571 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,5,19]) (top:=[570,498,89,118,519,280,81,9,3,1])
    (ts:=[(570,[498,89,118,519,280,81,9,3,1]),(109,[110,534,349,137,243,9,3,1]),(481,[404,299,273,474,27,3,1]),(407,[248,474,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime5,prime19,by simp⟩
  · decide +kernel
theorem prime34261 : Nat.Prime 34261 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,571]) (top:=[34260,5741,2871,23043,22287,27985,22217,34011,30352,16672,31275,256,16,4,2,1])
    (ts:=[(34260,[5741,2871,23043,22287,27985,22217,34011,30352,16672,31275,256,16,4,2,1]),(30201,[30202,10980,590,25483,21245,25517,31645,20300,14462,2048,32,4,2,1]),(19501,[29650,20150,23271,22593,4696,33733,12517,25826,8192,64,8,2,1]),(26170,[2084,32768,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime571,by simp⟩
  · decide +kernel
theorem prime263 : Nat.Prime 263 := by
  apply lucas_by_trace (a:=5) (fs:=[2,131]) (top:=[262,47,204,166,70,99,25,5,1])
    (ts:=[(262,[47,204,166,70,99,25,5,1]),(25,[5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime131,by simp⟩
  · decide +kernel
theorem prime36821 : Nat.Prime 36821 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,5,7,263]) (top:=[36820,32272,34547,19642,32042,18800,11552,76,24638,1292,20609,256,16,4,2,1])
    (ts:=[(36820,[32272,34547,19642,32042,18800,11552,76,24638,1292,20609,256,16,4,2,1]),(9520,[9899,33297,22567,25510,1713,19501,20556,10366,16384,128,8,2,1]),(25468,[9069,26068,20267,1394,22264,13854,9046,17588,1024,32,4,2,1]),(18420,[12319,1292,20609,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime7,prime263,by simp⟩
  · decide +kernel
theorem prime38069 : Nat.Prime 38069 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,31,307]) (top:=[38068,617,37760,4707,5687,13117,2554,23536,23741,3601,33730,512,16,4,2,1])
    (ts:=[(38068,[617,37760,4707,5687,13117,2554,23536,23741,3601,33730,512,16,4,2,1]),(29129,[32037,26604,29841,18826,7202,29391,512,16,4,2,1]),(27240,[26392,11358,32768,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime31,prime307,by simp⟩
  · decide +kernel
theorem prime39157 : Nat.Prime 39157 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,13,251]) (top:=[39156,38148,25513,24627,17230,32344,38917,1898,32248,20767,6674,14347,1296,36,6,1])
    (ts:=[(39156,[38148,25513,24627,17230,32344,38917,1898,32248,20767,6674,14347,1296,36,6,1]),(13567,[13568,23310,7982,29226,2581,32064,31351,36189,5680,5549,7499,216,6,1]),(36252,[5992,20404,21242,35468,28818,37693,34964,7451,7776,36,6,1]),(32074,[25375,7131,6674,14347,1296,36,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime13,prime251,by simp⟩
  · decide +kernel
theorem prime39733 : Nat.Prime 39733 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,7,11,43]) (top:=[39732,31104,35419,16784,15833,37674,13735,33812,13653,6586,7759,512,16,4,2,1])
    (ts:=[(39732,[31104,35419,16784,15833,37674,13735,33812,13653,6586,7759,512,16,4,2,1]),(1901,[1902,33733,22132,9185,32421,19652,22011,34831,19780,4096,64,8,2,1]),(11968,[24820,20956,28753,20942,1938,29045,24174,22339,2048,32,4,2,1]),(33983,[4708,22595,39297,24347,25193,2068,39041,16384,128,8,2,1]),(10703,[20931,8621,2879,4136,39041,16384,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime7,prime11,prime43,by simp⟩
  · decide +kernel
theorem prime41641 : Nat.Prime 41641 := by
  apply lucas_by_trace (a:=13) (fs:=[2,2,2,3,5,347]) (top:=[41640,33272,12635,6503,2467,40976,7397,22833,18587,38794,21803,6686,38165,169,13,1])
    (ts:=[(41640,[33272,12635,6503,2467,40976,7397,22833,18587,38794,21803,6686,38165,169,13,1]),(1743,[1744,12817,16762,8027,23721,5837,13041,22877,22171,31510,38094,2197,13,1]),(23659,[26438,9826,7137,23491,36682,7422,23695,11095,20128,25172,28561,169,13,1]),(10265,[13590,31358,36783,37171,2197,13,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime347,by simp⟩
  · decide +kernel
theorem prime41761 : Nat.Prime 41761 := by
  apply lucas_by_trace (a:=19) (fs:=[2,2,2,2,2,3,3,5,29]) (top:=[41760,41472,4913,36101,8756,4874,16761,27539,11733,29419,2071,3796,12200,361,19,1])
    (ts:=[(41760,[41472,4913,36101,8756,4874,16761,27539,11733,29419,2071,3796,12200,361,19,1]),(3376,[3377,15161,26113,37929,40233,33504,39383,32744,36429,19661,22995,6859,19,1]),(32388,[12822,10956,21402,33329,22639,24535,1945,13238,8530,32517,5038,361,19,1]),(6715,[2367,9114,38855,1118,17766,37694,30363,12200,361,19,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime3,prime3,prime5,prime29,by simp⟩
  · decide +kernel
theorem prime607 : Nat.Prime 607 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,101]) (top:=[606,62,260,17,311,259,81,9,3,1])
    (ts:=[(606,[62,260,17,311,259,81,9,3,1]),(210,[211,334,317,316,122,27,3,1]),(122,[27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime101,by simp⟩
  · decide +kernel
theorem prime3643 : Nat.Prime 3643 := by
  apply lucas_by_trace (a:=2) (fs:=[2,3,607]) (top:=[3642,2223,287,882,21,176,1001,1812,128,8,2,1])
    (ts:=[(3642,[2223,287,882,21,176,1001,1812,128,8,2,1]),(422,[423,1788,2660,1141,2492,3491,512,16,4,2,1]),(64,[8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime607,by simp⟩
  · decide +kernel
theorem prime43717 : Nat.Prime 43717 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,3,3643]) (top:=[43716,7321,27797,17226,29058,21350,16441,13100,6695,9731,9421,16734,3125,25,5,1])
    (ts:=[(43716,[7321,27797,17226,29058,21350,16441,13100,6695,9731,9421,16734,3125,25,5,1]),(38456,[38457,1104,43069,5095,14804,31155,1895,2193,39930,10387,34408,125,5,1]),(24897,[15625,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3643,by simp⟩
  · decide +kernel
theorem prime44221 : Nat.Prime 44221 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,11,67]) (top:=[44220,4001,42220,7283,775,31252,5393,39640,36339,31025,18765,1024,32,4,2,1])
    (ts:=[(44220,[4001,42220,7283,775,31252,5393,39640,36339,31025,18765,1024,32,4,2,1]),(39999,[40000,44021,4211,26297,43054,36843,10602,37426,13986,16384,128,8,2,1]),(33794,[25765,23639,34165,20864,16231,29225,26910,10684,42630,256,16,4,2,1]),(31076,[18707,30884,5412,7781,22303,3665,23446,32768,128,8,2,1]),(3507,[16274,25184,5035,40922,31493,1024,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime11,prime67,by simp⟩
  · decide +kernel
theorem prime44621 : Nat.Prime 44621 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,5,23,97]) (top:=[44620,40180,42401,41679,28531,11930,39822,13616,1951,2450,44586,1024,32,4,2,1])
    (ts:=[(44620,[40180,42401,41679,28531,11930,39822,13616,1951,2450,44586,1024,32,4,2,1]),(32692,[659,10833,19768,14202,30628,6413,22502,25627,41830,256,16,4,2,1]),(41546,[28991,14281,9723,22757,33684,26701,32768,128,8,2,1]),(4835,[18402,5236,26521,40141,16384,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime23,prime97,by simp⟩
  · decide +kernel
theorem prime44797 : Nat.Prime 44797 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3733]) (top:=[44796,8429,4215,9127,34765,8831,4688,5584,30434,37738,36490,1024,32,4,2,1])
    (ts:=[(44796,[8429,4215,9127,34765,8831,4688,5584,30434,37738,36490,1024,32,4,2,1]),(41949,[41950,39397,36459,2336,13803,16877,33604,22396,23664,16384,128,8,2,1]),(4096,[64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3733,by simp⟩
  · decide +kernel
theorem prime2411 : Nat.Prime 2411 := by
  apply lucas_by_trace (a:=6) (fs:=[2,5,241]) (top:=[2410,1168,1768,2329,486,2402,1093,2127,1296,36,6,1])
    (ts:=[(2410,[1168,1768,2329,486,2402,1093,2127,1296,36,6,1]),(214,[371,2101,1285,918,552,260,216,6,1]),(707,[543,36,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime5,prime241,by simp⟩
  · decide +kernel
theorem prime48221 : Nat.Prime 48221 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,5,2411]) (top:=[48220,3121,1561,16301,44516,21548,6239,42320,12151,16271,46375,2048,32,4,2,1])
    (ts:=[(48220,[3121,1561,16301,44516,21548,6239,42320,12151,16271,46375,2048,32,4,2,1]),(14800,[33126,23130,24457,25016,11053,45943,28681,37924,21039,512,16,4,2,1]),(35935,[1024,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime2411,by simp⟩
  · decide +kernel
theorem prime54401 : Nat.Prime 54401 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,2,2,2,5,5,17]) (top:=[54400,7529,24568,53052,10772,12084,533,24733,2429,49442,47714,16694,729,27,3,1])
    (ts:=[(54400,[7529,24568,53052,10772,12084,533,24733,2429,49442,47714,16694,729,27,3,1]),(40335,[44110,6408,965,33525,33441,26882,20486,2399,20121,4648,243,9,3,1]),(53890,[40747,3686,10714,36199,39778,17950,52172,41832,729,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime5,prime5,prime17,by simp⟩
  · decide +kernel
theorem prime54521 : Nat.Prime 54521 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,5,29,47]) (top:=[54520,4909,48941,15240,47377,36562,11476,36576,9248,36798,33554,13214,729,27,3,1])
    (ts:=[(54520,[4909,48941,15240,47377,36562,11476,36576,9248,36798,33554,13214,729,27,3,1]),(13644,[23809,24148,32700,21278,15279,45283,41433,44000,8664,4528,243,9,3,1]),(21917,[51031,21261,2145,8448,470,33622,39642,2187,27,3,1]),(49097,[12574,31281,31096,40079,37006,48784,19683,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime5,prime29,prime47,by simp⟩
  · decide +kernel
theorem prime54833 : Nat.Prime 54833 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,23,149]) (top:=[54832,9349,4057,51656,37154,43716,24390,45577,38375,38720,28328,4166,729,27,3,1])
    (ts:=[(54832,[9349,4057,51656,37154,43716,24390,45577,38375,38720,28328,4166,729,27,3,1]),(6299,[33662,30513,47916,34623,51595,13722,25344,19683,81,9,3,1]),(46346,[39188,21129,37601,17296,12648,243,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime23,prime149,by simp⟩
  · decide +kernel
theorem prime55633 : Nat.Prime 55633 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,2,3,19,61]) (top:=[55632,53604,49904,33676,5510,13399,37466,15806,44086,20119,31513,3839,15625,125,5,1])
    (ts:=[(55632,[53604,49904,33676,5510,13399,37466,15806,44086,20119,31513,3839,15625,125,5,1]),(40236,[40237,25233,33466,32015,3632,26889,39004,22433,37437,35780,5970,625,25,5,1]),(52012,[9864,47881,3065,9120,10346,21129,53667,37984,3125,25,5,1]),(4096,[55569,39401,51577,11390,46299,19195,22492,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime19,prime61,by simp⟩
  · decide +kernel
theorem prime55901 : Nat.Prime 55901 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,5,5,13,43]) (top:=[55900,53760,54831,50306,27044,19290,16043,11045,49167,48824,55328,8192,64,8,2,1])
    (ts:=[(55900,[53760,54831,50306,27044,19290,16043,11045,49167,48824,55328,8192,64,8,2,1]),(37365,[26978,4557,26299,13284,17788,30211,35302,13344,28815,1024,32,4,2,1]),(40634,[28422,31657,18651,23465,42279,50454,19229,9635,256,16,4,2,1]),(53502,[51705,48726,14433,30249,1668,42358,1024,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime5,prime13,prime43,by simp⟩
  · decide +kernel
theorem prime56093 : Nat.Prime 56093 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,37,379]) (top:=[56092,1381,691,17282,17079,45755,43221,52335,30441,25551,43272,8192,64,8,2,1])
    (ts:=[(56092,[1381,691,17282,17079,45755,43221,52335,30441,25551,43272,8192,64,8,2,1]),(19765,[27025,25945,18429,4717,16414,30751,2048,32,4,2,1]),(36303,[17042,53151,37772,512,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime37,prime379,by simp⟩
  · decide +kernel
theorem prime2347 : Nat.Prime 2347 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,17,23]) (top:=[2346,2273,796,1338,2122,1237,1199,907,81,9,3,1])
    (ts:=[(2346,[2273,796,1338,2122,1237,1199,907,81,9,3,1]),(1284,[1285,1136,890,164,987,1019,729,27,3,1]),(848,[258,659,1182,1867,81,9,3,1]),(346,[2081,614,1019,729,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime17,prime23,by simp⟩
  · decide +kernel
theorem prime14083 : Nat.Prime 14083 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,2347]) (top:=[14082,11239,12185,3548,10907,8183,1923,11963,4190,2944,729,27,3,1])
    (ts:=[(14082,[11239,12185,3548,10907,8183,1923,11963,4190,2944,729,27,3,1]),(2775,[2776,5620,4031,11576,1901,9479,1722,11242,5600,81,9,3,1]),(729,[27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime2347,by simp⟩
  · decide +kernel
theorem prime56333 : Nat.Prime 56333 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,14083]) (top:=[56332,50952,2690,26121,32296,33640,19067,21028,9893,485,32522,8192,64,8,2,1])
    (ts:=[(56332,[50952,2690,26121,32296,33640,19067,21028,9893,485,32522,8192,64,8,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime14083,by simp⟩
  · decide +kernel
theorem prime57193 : Nat.Prime 57193 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,3,2383]) (top:=[57192,8929,6237,8456,1792,8086,31193,13995,53234,15331,26419,32926,15625,125,5,1])
    (ts:=[(57192,[8929,6237,8456,1792,8086,31193,13995,53234,15331,26419,32926,15625,125,5,1]),(20918,[20919,15516,18545,55121,16694,44269,35881,36301,23524,3543,8563,625,25,5,1]),(53744,[40901,15625,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime2383,by simp⟩
  · decide +kernel
theorem prime1153 : Nat.Prime 1153 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,2,2,2,2,3,3]) (top:=[1152,140,1030,1086,286,943,1096,625,25,5,1])
    (ts:=[(1152,[140,1030,1086,286,943,1096,625,25,5,1]),(650,[651,87,754,188,946,636,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime3,prime3,by simp⟩
  · decide +kernel
theorem prime59957 : Nat.Prime 59957 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,13,1153]) (top:=[59956,2521,1261,55611,915,24832,5483,35948,56550,34418,15934,16384,128,8,2,1])
    (ts:=[(59956,[2521,1261,55611,915,24832,5483,35948,56550,34418,15934,16384,128,8,2,1]),(19243,[57790,44752,10473,14090,8476,8927,1014,22316,512,16,4,2,1]),(21148,[16981,8192,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime13,prime1153,by simp⟩
  · decide +kernel
theorem prime60901 : Nat.Prime 60901 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,5,7,29]) (top:=[60900,349,60726,44459,29122,14525,2310,2065,30861,19562,28597,16384,128,8,2,1])
    (ts:=[(60900,[349,60726,44459,29122,14525,2310,2065,30861,19562,28597,16384,128,8,2,1]),(2108,[2109,56021,1560,42196,43159,25596,29023,56100,50848,37080,512,16,4,2,1]),(53297,[13751,43289,2551,25638,60286,34323,37131,45175,45171,2048,32,4,2,1]),(53456,[41657,30212,44392,17839,53532,29473,13990,31245,4635,256,16,4,2,1]),(11633,[59908,3092,32934,13261,33948,46073,4635,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime5,prime7,prime29,by simp⟩
  · decide +kernel
theorem prime62981 : Nat.Prime 62981 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,5,47,67]) (top:=[62980,8101,4051,49595,29096,60170,41617,11135,58706,56358,41736,32768,128,8,2,1])
    (ts:=[(62980,[8101,4051,49595,29096,60170,41617,11135,58706,56358,41736,32768,128,8,2,1]),(20135,[56827,54830,9425,17271,51235,55230,22596,6195,24270,4096,64,8,2,1]),(55164,[47607,1840,32471,28316,10111,40880,1024,32,4,2,1]),(41129,[54170,10246,22567,22790,20868,16384,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime47,prime67,by simp⟩
  · decide +kernel
theorem prime3491 : Nat.Prime 3491 := by
  apply lucas_by_trace (a:=2) (fs:=[2,5,349]) (top:=[3490,796,2159,281,2179,2441,2742,1210,64,8,2,1])
    (ts:=[(3490,[796,2159,281,2179,2441,2742,1210,64,8,2,1]),(1231,[2968,3330,3053,487,2552,1024,32,4,2,1]),(1024,[32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime5,prime349,by simp⟩
  · decide +kernel
theorem prime69821 : Nat.Prime 69821 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,5,3491]) (top:=[69820,60360,3754,31923,41114,4943,51088,21206,20830,46433,10729,50269,39479,2401,49,7,1])
    (ts:=[(69820,[60360,3754,31923,41114,4943,51088,21206,20830,46433,10729,50269,39479,2401,49,7,1]),(64026,[20656,50533,60404,57508,20222,47303,63581,7081,26739,14590,47828,343,7,1]),(66301,[49304,16807,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime3491,by simp⟩
  · decide +kernel
theorem prime71333 : Nat.Prime 71333 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,17,1049]) (top:=[71332,4421,69122,69562,53643,62964,2402,52372,46922,9372,29464,59739,256,16,4,2,1])
    (ts:=[(71332,[4421,69122,69562,53643,62964,2402,52372,46922,9372,29464,59739,256,16,4,2,1]),(35616,[69473,50342,8803,68543,70959,18419,7366,65536,256,16,4,2,1]),(4686,[29464,59739,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime17,prime1049,by simp⟩
  · decide +kernel
theorem prime3821 : Nat.Prime 3821 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,5,191]) (top:=[3820,376,561,1632,3469,2225,3359,2898,2187,27,3,1])
    (ts:=[(3820,[376,561,1632,3469,2225,3359,2898,2187,27,3,1]),(1753,[2400,2084,731,2487,1446,1381,243,9,3,1]),(3450,[1734,243,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime191,by simp⟩
  · decide +kernel
theorem prime76421 : Nat.Prime 76421 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,5,3821]) (top:=[76420,72492,49846,66138,66990,21413,20448,27650,64389,3922,37574,42440,19683,81,9,3,1])
    (ts:=[(76420,[72492,49846,66138,66990,21413,20448,27650,64389,3922,37574,42440,19683,81,9,3,1]),(21929,[55449,61812,52988,71222,46997,66238,53108,28212,49963,44867,2187,27,3,1]),(76276,[59049,243,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime3821,by simp⟩
  · decide +kernel
theorem prime76801 : Nat.Prime 76801 := by
  apply lucas_by_trace (a:=17) (fs:=[2,2,2,2,2,2,2,2,2,2,3,5,5]) (top:=[76800,3061,6166,72561,26767,44921,52201,73719,75389,41952,57214,1915,66805,6720,289,17,1])
    (ts:=[(76800,[3061,6166,72561,26767,44921,52201,73719,75389,41952,57214,1915,66805,6720,289,17,1]),(38160,[38161,6561,76720,27549,18498,34085,1554,74921,37094,64777,42292,22055,4913,17,1]),(68318,[11754,20868,15068,40027,53790,46774,42148,61268,40926,33891,67731,4913,17,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime3,prime5,prime5,by simp⟩
  · decide +kernel
theorem prime19483 : Nat.Prime 19483 := by
  apply lucas_by_trace (a:=2) (fs:=[2,3,17,191]) (top:=[19482,7569,87,19076,5482,7082,13780,9573,14178,17730,512,16,4,2,1])
    (ts:=[(19482,[7569,87,19076,5482,7082,13780,9573,14178,17730,512,16,4,2,1]),(15005,[15006,13045,8820,10635,14231,5842,13748,4706,4096,64,8,2,1]),(8518,[10521,1948,12356,908,6643,14174,256,16,4,2,1]),(11684,[8013,4706,4096,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime17,prime191,by simp⟩
  · decide +kernel
theorem prime77933 : Nat.Prime 77933 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,19483]) (top:=[77932,73312,75623,62612,72601,55812,23220,62309,71447,59426,32979,56690,512,16,4,2,1])
    (ts:=[(77932,[73312,75623,62612,72601,55812,23220,62309,71447,59426,32979,56690,512,16,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime19483,by simp⟩
  · decide +kernel
theorem prime683 : Nat.Prime 683 := by
  apply lucas_by_trace (a:=5) (fs:=[2,11,31]) (top:=[682,198,134,313,425,91,393,25,5,1])
    (ts:=[(682,[198,134,313,425,91,393,25,5,1]),(651,[427,247,263,125,5,1]),(76,[455,393,25,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime11,prime31,by simp⟩
  · decide +kernel
theorem prime1367 : Nat.Prime 1367 := by
  apply lucas_by_trace (a:=5) (fs:=[2,683]) (top:=[1366,833,1092,1240,329,1218,1144,391,25,5,1])
    (ts:=[(1366,[833,1092,1240,329,1218,1144,391,25,5,1]),(25,[5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime683,by simp⟩
  · decide +kernel
theorem prime82021 : Nat.Prime 82021 := by
  apply lucas_by_trace (a:=22) (fs:=[2,2,3,5,1367]) (top:=[82020,5449,33742,13577,47048,28395,6241,81942,31818,37172,53106,29591,25496,68330,484,22,1])
    (ts:=[(82020,[5449,33742,13577,47048,28395,6241,81942,31818,37172,53106,29591,25496,68330,484,22,1]),(77135,[77136,49010,18942,79396,60770,38649,4200,62225,17354,25604,73919,26882,10648,22,1]),(51221,[8590,58770,68829,13542,17402,59401,18962,60631,48517,15996,51570,70214,484,22,1]),(19307,[22978,15640,17257,10648,22,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime1367,by simp⟩
  · decide +kernel
theorem prime6949 : Nat.Prime 6949 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,193]) (top:=[6948,6017,3940,6274,4266,173,6549,4742,1243,64,8,2,1])
    (ts:=[(6948,[6017,3940,6274,4266,173,6549,4742,1243,64,8,2,1]),(1942,[1943,3204,435,2036,2810,2703,5031,512,16,4,2,1]),(2703,[5031,512,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime193,by simp⟩
  · decide +kernel
theorem prime83389 : Nat.Prime 83389 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,6949]) (top:=[83388,78080,2654,19793,82448,71228,67652,43099,41721,11212,61017,47908,1024,32,4,2,1])
    (ts:=[(83388,[78080,2654,19793,82448,71228,67652,43099,41721,11212,61017,47908,1024,32,4,2,1]),(14025,[14026,75737,35853,16456,68881,21078,30830,14821,35196,44827,8192,64,8,2,1]),(4096,[64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime6949,by simp⟩
  · decide +kernel
theorem prime83641 : Nat.Prime 83641 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,5,17,41]) (top:=[83640,409,45282,5831,4582,40025,37418,5236,72145,79806,16708,17915,19592,16807,49,7,1])
    (ts:=[(83640,[409,45282,5831,4582,40025,37418,5236,72145,79806,16708,17915,19592,16807,49,7,1]),(11323,[11324,52789,63323,48415,1491,33573,31547,79961,62939,2291,28776,34008,343,7,1]),(69952,[35788,12434,59640,20793,53486,42460,33543,38657,29977,530,77213,2401,49,7,1]),(61779,[58778,30911,34281,70958,19535,74464,41308,14508,38645,2401,49,7,1]),(49030,[74557,64604,16696,57159,81016,64026,71768,70774,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime17,prime41,by simp⟩
  · decide +kernel
theorem prime10631 : Nat.Prime 10631 := by
  apply lucas_by_trace (a:=11) (fs:=[2,5,1063]) (top:=[10630,4174,2594,115,6195,2375,9930,3912,8581,6480,1586,121,11,1])
    (ts:=[(10630,[4174,2594,115,6195,2375,9930,3912,8581,6480,1586,121,11,1]),(2287,[9094,8462,2682,6083,2265,7436,26,6028,4010,121,11,1]),(6480,[1586,121,11,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime5,prime1063,by simp⟩
  · decide +kernel
theorem prime85049 : Nat.Prime 85049 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,10631]) (top:=[85048,82828,26263,57282,23320,66209,20120,13542,44865,27592,68028,30548,59049,243,9,3,1])
    (ts:=[(85048,[82828,26263,57282,23320,66209,20120,13542,44865,27592,68028,30548,59049,243,9,3,1]),(6561,[81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime10631,by simp⟩
  · decide +kernel
theorem prime86413 : Nat.Prime 86413 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,19,379]) (top:=[86412,81204,83809,27855,20791,67576,70842,29555,31875,47091,16350,23240,1024,32,4,2,1])
    (ts:=[(86412,[81204,83809,27855,20791,67576,70842,29555,31875,47091,16350,23240,1024,32,4,2,1]),(81849,[81850,76112,38379,59915,26124,47582,26026,67067,84513,36678,16384,128,8,2,1]),(52145,[8856,6704,77550,3514,31046,44573,28482,44659,256,16,4,2,1]),(35382,[9029,82613,36678,16384,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime19,prime379,by simp⟩
  · decide +kernel
theorem prime23773 : Nat.Prime 23773 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,3,7,283]) (top:=[23772,18590,20681,19102,3058,12902,5780,34,6719,22068,22156,3125,25,5,1])
    (ts:=[(23772,[18590,20681,19102,3058,12902,5780,34,6719,22068,22156,3125,25,5,1]),(8580,[8581,14630,1225,35,19785,11986,11480,20767,11614,6806,125,5,1]),(22590,[1233,5046,629,10297,21920,14035,832,7121,15625,125,5,1]),(15552,[7504,9441,18695,3125,25,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime7,prime283,by simp⟩
  · decide +kernel
theorem prime95093 : Nat.Prime 95093 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,23773]) (top:=[95092,88972,92033,37789,22056,54396,42936,56429,31953,62332,61878,20424,2048,32,4,2,1])
    (ts:=[(95092,[88972,92033,37789,22056,54396,42936,56429,31953,62332,61878,20424,2048,32,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime23773,by simp⟩
  · decide +kernel
theorem prime100801 : Nat.Prime 100801 := by
  apply lucas_by_trace (a:=11) (fs:=[2,2,2,2,2,2,3,3,5,5,7]) (top:=[100800,449,66531,1842,20593,19216,17120,47461,9549,20527,63512,17321,27428,57944,1331,11,1])
    (ts:=[(100800,[449,66531,1842,20593,19216,17120,47461,9549,20527,63512,17321,27428,57944,1331,11,1]),(12300,[12301,21355,44888,4882,32524,62854,52561,46515,1606,95741,82965,55955,14641,121,11,1]),(32768,[37416,6297,25986,17913,1277,46319,70582,93442,65756,49320,10699,14641,121,11,1]),(22239,[15674,62059,94797,35360,100432,89491,18242,52610,82246,93156,32578,1331,11,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime3,prime3,prime5,prime5,prime7,by simp⟩
  · decide +kernel
theorem prime101333 : Nat.Prime 101333 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,7,7,11,47]) (top:=[101332,92592,96963,49133,59887,27074,22365,98565,34012,61515,41794,57271,4096,64,8,2,1])
    (ts:=[(101332,[92592,96963,49133,59887,27074,22365,98565,34012,61515,41794,57271,4096,64,8,2,1]),(90988,[67445,38684,77856,78877,19828,74440,7484,80316,4339,16384,128,8,2,1]),(14965,[40281,42917,884,75232,1288,84731,75345,48727,29739,256,16,4,2,1]),(9467,[27548,100974,47806,22530,23709,37515,65536,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime7,prime7,prime11,prime47,by simp⟩
  · decide +kernel
theorem prime106261 : Nat.Prime 106261 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,7,11,23]) (top:=[106260,461,231,20121,8811,92153,20852,16651,2272,19252,1931,82217,4096,64,8,2,1])
    (ts:=[(106260,[461,231,20121,8811,92153,20852,16651,2272,19252,1931,82217,4096,64,8,2,1]),(36490,[36491,73609,1689,87676,104434,24548,46205,35726,78921,15748,24811,256,16,4,2,1]),(60213,[28958,101445,39458,91187,57111,78812,37579,57816,103046,92227,1024,32,4,2,1]),(101019,[11744,74589,36789,78150,105415,4735,84240,69292,40340,16384,128,8,2,1]),(26355,[59815,61858,26312,4891,5735,12299,56677,19723,49622,512,16,4,2,1]),(82628,[47874,100930,77002,4839,54983,100063,62992,49622,512,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime7,prime11,prime23,by simp⟩
  · decide +kernel
theorem prime107137 : Nat.Prime 107137 := by
  apply lucas_by_trace (a:=10) (fs:=[2,2,2,2,2,2,2,3,3,3,31]) (top:=[107136,105468,96139,63157,13286,97678,92591,106062,84757,89308,69043,83866,89405,35767,1000,10,1])
    (ts:=[(107136,[105468,96139,63157,13286,97678,92591,106062,84757,89308,69043,83866,89405,35767,1000,10,1]),(54001,[54002,25452,99787,77407,26191,13425,82660,89944,78404,63956,98872,41179,10000,100,10,1]),(96365,[48801,6145,22277,86355,93105,47532,88701,89405,35767,1000,10,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime3,prime3,prime3,prime31,by simp⟩
  · decide +kernel
theorem prime109313 : Nat.Prime 109313 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,2,2,2,2,7,61]) (top:=[109312,8933,52928,87301,80224,44536,31549,33789,14248,107521,42320,35968,63941,729,27,3,1])
    (ts:=[(109312,[8933,52928,87301,80224,44536,31549,33789,14248,107521,42320,35968,63941,729,27,3,1]),(13528,[31673,34449,40530,18080,18683,30196,55182,6500,71270,28904,2187,27,3,1]),(63794,[11896,91690,62599,5388,49510,105086,82510,2187,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime7,prime61,by simp⟩
  · decide +kernel
theorem prime110569 : Nat.Prime 110569 := by
  apply lucas_by_trace (a:=29) (fs:=[2,2,2,3,17,271]) (top:=[110568,6733,103291,36499,92957,35641,69160,91211,82538,28316,51201,52249,27580,72670,24389,29,1])
    (ts:=[(110568,[6733,103291,36499,92957,35641,69160,91211,82538,28316,51201,52249,27580,72670,24389,29,1]),(16455,[16456,109192,91303,15155,60042,105433,89361,4456,75918,80448,5862,81382,43867,841,29,1]),(100318,[97457,63112,40856,57573,109862,84667,49971,66618,42891,72670,24389,29,1]),(100240,[90066,22825,11762,66618,42891,72670,24389,29,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime17,prime271,by simp⟩
  · decide +kernel
theorem prime2791 : Nat.Prime 2791 := by
  apply lucas_by_trace (a:=6) (fs:=[2,3,3,5,31]) (top:=[2790,1787,824,2553,1080,2168,743,1952,2194,36,6,1])
    (ts:=[(2790,[1787,824,2553,1080,2168,743,1952,2194,36,6,1]),(91,[92,2052,1181,437,903,1146,836,216,6,1]),(800,[577,850,2241,2363,1928,2225,1296,36,6,1]),(1627,[2691,1667,548,2194,36,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime3,prime5,prime31,by simp⟩
  · decide +kernel
theorem prime111641 : Nat.Prime 111641 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,5,2791]) (top:=[111640,7921,111552,36199,39246,59975,106612,12524,62848,13250,95280,63875,31349,729,27,3,1])
    (ts:=[(111640,[7921,111552,36199,39246,59975,106612,12524,62848,13250,95280,63875,31349,729,27,3,1]),(81579,[59025,93024,110230,93439,97213,20916,761,88533,100568,38067,59049,243,9,3,1]),(24399,[12689,59049,243,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime5,prime2791,by simp⟩
  · decide +kernel
theorem prime7561 : Nat.Prime 7561 := by
  apply lucas_by_trace (a:=13) (fs:=[2,2,2,3,3,3,5,7]) (top:=[7560,2923,3109,4468,5464,1235,2069,1939,3918,7339,2197,13,1])
    (ts:=[(7560,[2923,3109,4468,5464,1235,2069,1939,3918,7339,2197,13,1]),(1298,[1299,1568,6343,1660,139,6093,4696,287,5878,169,13,1]),(5087,[1626,1151,2871,5246,2488,5438,3137,804,169,13,1]),(3859,[2270,3716,6981,2056,3015,4335,4675,5878,169,13,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime3,prime3,prime5,prime7,by simp⟩
  · decide +kernel
theorem prime120977 : Nat.Prime 120977 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,7561]) (top:=[120976,117396,27784,118972,90348,43410,83998,96708,112395,109766,10026,53688,64866,2187,27,3,1])
    (ts:=[(120976,[117396,27784,118972,90348,43410,83998,96708,112395,109766,10026,53688,64866,2187,27,3,1]),(99886,[6561,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime7561,by simp⟩
  · decide +kernel
theorem prime124769 : Nat.Prime 124769 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,2,7,557]) (top:=[124768,123652,73848,117629,49073,55608,63278,116384,60288,123349,101532,98015,472,2187,27,3,1])
    (ts:=[(124768,[123652,73848,117629,49073,55608,63278,116384,60288,123349,101532,98015,472,2187,27,3,1]),(2457,[39473,19728,30802,77180,22311,46363,119794,29283,78768,4248,6561,81,9,3,1]),(53888,[117289,33601,38617,41747,2187,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime7,prime557,by simp⟩
  · decide +kernel
theorem prime129341 : Nat.Prime 129341 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,5,29,223]) (top:=[129340,121780,125561,110155,61701,60051,21015,63510,70083,94693,31821,35025,32768,128,8,2,1])
    (ts:=[(129340,[121780,125561,110155,61701,60051,21015,63510,70083,94693,31821,35025,32768,128,8,2,1]),(15524,[9184,59696,98977,4632,68532,49186,6336,17725,128066,55113,4096,64,8,2,1]),(126263,[79900,79402,98205,77533,67079,96429,21518,1731,256,16,4,2,1]),(24505,[43013,24803,124727,86072,3462,512,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime29,prime223,by simp⟩
  · decide +kernel
theorem prime132749 : Nat.Prime 132749 := by
  apply lucas_by_trace (a:=10) (fs:=[2,2,7,11,431]) (top:=[132748,127888,56224,80093,24134,36794,89243,23734,27107,43700,74532,44820,83563,40003,10000,100,10,1])
    (ts:=[(132748,[127888,56224,80093,24134,36794,89243,23734,27107,43700,74532,44820,83563,40003,10000,100,10,1]),(16763,[58746,113093,107550,31794,120375,101724,66328,88070,128262,125862,1783,10000,100,10,1]),(94956,[47541,54520,69180,107285,97327,96821,5594,44437,1812,45551,100000,100,10,1]),(128041,[94899,57413,87879,63879,1783,10000,100,10,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime7,prime11,prime431,by simp⟩
  · decide +kernel
theorem prime135721 : Nat.Prime 135721 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,3,5,13,29]) (top:=[135720,521,40916,58830,45828,50232,21511,55425,76776,383,55188,89160,2570,64519,2401,49,7,1])
    (ts:=[(135720,[521,40916,58830,45828,50232,21511,55425,76776,383,55188,89160,2570,64519,2401,49,7,1]),(76669,[76670,93146,107017,80483,22714,55522,13623,107422,23308,10557,107263,7494,16807,49,7,1]),(91888,[6183,120902,115533,19284,72497,64696,6386,74094,10851,75726,95764,117649,343,7,1]),(38787,[30176,107584,328,110617,77210,73695,39451,132786,63125,39848,16807,49,7,1]),(15051,[57510,8233,44903,5130,94873,121209,44655,125930,44470,2401,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime3,prime5,prime13,prime29,by simp⟩
  · decide +kernel
theorem prime152717 : Nat.Prime 152717 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,73,523]) (top:=[152716,7517,148958,107457,111774,12207,111876,152000,36987,60234,101926,67586,109427,512,16,4,2,1])
    (ts:=[(152716,[7517,148958,107457,111774,12207,111876,152000,36987,60234,101926,67586,109427,512,16,4,2,1]),(129881,[88011,84337,113909,67489,134423,107105,65536,256,16,4,2,1]),(60233,[122067,50963,33793,109427,512,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime73,prime523,by simp⟩
  · decide +kernel
theorem prime160441 : Nat.Prime 160441 := by
  apply lucas_by_trace (a:=11) (fs:=[2,2,2,3,5,7,191]) (top:=[160440,7621,123080,78825,135687,152605,100872,138602,37847,32847,79476,32515,108751,106755,14641,121,11,1])
    (ts:=[(160440,[7621,123080,78825,135687,152605,100872,138602,37847,32847,79476,32515,108751,106755,14641,121,11,1]),(154459,[154460,23578,29279,71557,39708,20461,99543,90562,143224,52472,48080,144174,6710,1331,11,1]),(89620,[113591,65879,129720,104136,91468,98191,124875,47478,124146,128538,117426,73810,1331,11,1]),(35808,[443,62627,71633,157342,119632,97238,10655,103404,99907,29799,82075,610,121,11,1]),(127253,[127908,48014,131495,52472,48080,144174,6710,1331,11,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime7,prime191,by simp⟩
  · decide +kernel
theorem prime161881 : Nat.Prime 161881 := by
  apply lucas_by_trace (a:=21) (fs:=[2,2,2,3,5,19,71]) (top:=[161880,161312,43156,124197,141067,30360,126783,39540,98295,120640,28341,24263,131026,74054,32600,441,21,1])
    (ts:=[(161880,[161312,43156,124197,141067,30360,126783,39540,98295,120640,28341,24263,131026,74054,32600,441,21,1]),(108275,[108276,93695,149535,23290,94973,130476,110707,143708,129361,99368,4437,29047,131072,9261,21,1]),(64659,[72718,145595,151904,6503,30587,132276,67195,38862,22768,35116,21128,535,9261,21,1]),(150985,[42618,144593,6536,109036,131027,70402,85386,107461,119926,11235,32600,441,21,1]),(98646,[2226,65534,139890,10222,26500,121049,90231,11235,32600,441,21,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime19,prime71,by simp⟩
  · decide +kernel
theorem prime205441 : Nat.Prime 205441 := by
  apply lucas_by_trace (a:=13) (fs:=[2,2,2,2,2,2,2,3,5,107]) (top:=[205440,641,6537,17712,188670,31179,87394,114678,56181,43698,178128,114480,22433,33405,101666,2197,13,1])
    (ts:=[(205440,[641,6537,17712,188670,31179,87394,114678,56181,43698,178128,114480,22433,33405,101666,2197,13,1]),(16548,[16549,75664,37684,50483,96036,54210,93100,54378,10090,182562,188434,12201,129951,28561,169,13,1]),(9271,[112767,71110,129903,193677,204541,186211,7664,67171,58632,67645,44825,184973,165852,169,13,1]),(136134,[146027,155216,66102,123135,83406,21406,48348,89012,2197,13,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime3,prime5,prime107,by simp⟩
  · decide +kernel
theorem prime331 : Nat.Prime 331 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,5,11]) (top:=[330,21,190,280,131,243,9,3,1])
    (ts:=[(330,[21,190,280,131,243,9,3,1]),(299,[300,10,227,67,27,3,1]),(64,[8,171,272,81,9,3,1]),(270,[57,201,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime5,prime11,by simp⟩
  · decide +kernel
theorem prime218461 : Nat.Prime 218461 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,5,11,331]) (top:=[218460,661,179569,38898,21753,186926,80150,18457,68939,16341,185205,82819,190877,3131,46656,216,6,1])
    (ts:=[(218460,[661,179569,38898,21753,186926,80150,18457,68939,16341,185205,82819,190877,3131,46656,216,6,1]),(61389,[61390,55617,73672,124111,141989,209040,213760,90440,152665,165499,154518,125478,150389,1296,36,6,1]),(43260,[128476,105438,95746,175709,21902,136488,69825,128146,145723,91309,84504,170940,7776,36,6,1]),(184048,[82226,142180,192239,158658,103461,127660,1447,17299,169816,147988,28490,1296,36,6,1]),(61001,[29410,52328,163509,197269,14084,170940,7776,36,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime11,prime331,by simp⟩
  · decide +kernel
theorem prime55243 : Nat.Prime 55243 := by
  apply lucas_by_trace (a:=2) (fs:=[2,3,3,3,3,11,31]) (top:=[55242,46075,24037,6323,44893,43035,10320,24754,45103,19895,43862,8192,64,8,2,1])
    (ts:=[(55242,[46075,24037,6323,44893,43035,10320,24754,45103,19895,43862,8192,64,8,2,1]),(1774,[1775,22590,19272,51951,49925,31622,11953,28979,28686,20586,256,16,4,2,1]),(8147,[20108,3527,21989,18163,28380,8031,17032,27101,512,16,4,2,1]),(40260,[12412,39300,19661,3489,24337,32481,8192,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime3,prime3,prime3,prime11,prime31,by simp⟩
  · decide +kernel
theorem prime220973 : Nat.Prime 220973 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,55243]) (top:=[220972,2741,219602,133928,85854,167752,134667,148007,66259,196817,15181,27002,154045,8192,64,8,2,1])
    (ts:=[(220972,[2741,219602,133928,85854,167752,134667,148007,66259,196817,15181,27002,154045,8192,64,8,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime55243,by simp⟩
  · decide +kernel
theorem prime29009 : Nat.Prime 29009 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,7,7,37]) (top:=[29008,2693,9056,11217,6459,26691,5062,4183,2018,4422,25493,2187,27,3,1])
    (ts:=[(29008,[2693,9056,11217,6459,26691,5062,4183,2018,4422,25493,2187,27,3,1]),(26727,[14434,16756,23608,19307,1215,11994,10074,26374,6561,81,9,3,1]),(17428,[8905,14103,16630,23744,1129,9279,729,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime7,prime7,prime37,by simp⟩
  · decide +kernel
theorem prime232073 : Nat.Prime 232073 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,29009]) (top:=[232072,2809,53,215860,182679,77311,31701,229863,140115,54082,225552,1471,146203,141509,2187,27,3,1])
    (ts:=[(232072,[2809,53,215860,182679,77311,31701,229863,140115,54082,225552,1471,146203,141509,2187,27,3,1]),(6561,[81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime29009,by simp⟩
  · decide +kernel
theorem prime248041 : Nat.Prime 248041 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,3,5,13,53]) (top:=[248040,5501,106630,100470,140841,214660,101483,45494,229795,92278,224326,207509,159490,216595,79420,343,7,1])
    (ts:=[(248040,[5501,106630,100470,140841,214660,101483,45494,229795,92278,224326,207509,159490,216595,79420,343,7,1]),(72902,[72903,48395,159221,221482,159184,88954,239509,203145,66558,75537,176999,62449,204591,16807,49,7,1]),(15035,[185856,226743,184977,212329,57772,160715,201695,33022,72921,230909,123285,103319,117649,343,7,1]),(16133,[112242,147878,120400,214702,85736,50310,41963,54665,234094,127826,170965,2401,49,7,1]),(100907,[184764,146729,70376,16401,184526,149547,33442,127826,170965,2401,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime3,prime5,prime13,prime53,by simp⟩
  · decide +kernel
theorem prime821 : Nat.Prime 821 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,5,41]) (top:=[820,295,673,765,162,812,64,8,2,1])
    (ts:=[(820,[295,673,765,162,812,64,8,2,1]),(470,[660,481,159,203,32,4,2,1]),(159,[203,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime41,by simp⟩
  · decide +kernel
theorem prime252869 : Nat.Prime 252869 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,7,11,821]) (top:=[252868,246160,249515,140950,16484,42372,48510,33662,167387,171113,23798,181120,60050,32768,128,8,2,1])
    (ts:=[(252868,[246160,249515,140950,16484,42372,48510,33662,167387,171113,23798,181120,60050,32768,128,8,2,1]),(208968,[187829,76297,134772,210404,186563,64599,245440,224682,183386,151517,131072,256,16,4,2,1]),(113967,[140249,59702,64588,106898,211529,77486,170372,216512,198790,148400,2048,32,4,2,1]),(218102,[214362,209460,200660,18550,512,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime7,prime11,prime821,by simp⟩
  · decide +kernel
theorem prime7297 : Nat.Prime 7297 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,2,2,2,2,3,19]) (top:=[7296,3553,3269,1833,6429,749,383,4717,5648,5155,125,5,1])
    (ts:=[(7296,[3553,3269,1833,6429,749,383,4717,5648,5155,125,5,1]),(3535,[3536,5579,4615,2097,1903,2604,5854,4826,625,25,5,1]),(1691,[2424,2809,53,171,4896,1031,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime3,prime19,by simp⟩
  · decide +kernel
theorem prime262693 : Nat.Prime 262693 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,3,3,7297]) (top:=[262692,4409,258272,221086,196040,116693,134092,191612,49344,150398,129913,71153,31708,34645,127932,625,25,5,1])
    (ts:=[(262692,[4409,258272,221086,196040,116693,134092,191612,49344,150398,129913,71153,31708,34645,127932,625,25,5,1]),(112509,[112510,174896,205883,103950,48253,86634,255678,48804,79190,126137,114522,36109,45984,3125,25,5,1]),(115525,[78046,114274,625,25,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime7297,by simp⟩
  · decide +kernel
theorem prime302873 : Nat.Prime 302873 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,17,17,131]) (top:=[302872,3209,296971,242532,141133,35685,99188,253513,140640,180539,224119,263090,228258,45922,19683,81,9,3,1])
    (ts:=[(302872,[3209,296971,242532,141133,35685,99188,253513,140640,180539,224119,263090,228258,45922,19683,81,9,3,1]),(293202,[80733,231517,46401,166898,32914,264625,78049,89249,25362,116265,6561,81,9,3,1]),(127786,[267448,169177,53427,187781,289612,228258,45922,19683,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime17,prime17,prime131,by simp⟩
  · decide +kernel
theorem prime306457 : Nat.Prime 306457 := by
  apply lucas_by_trace (a:=10) (fs:=[2,2,2,3,113,113]) (top:=[306456,299768,152615,280125,160050,177978,288608,276395,258821,294068,73724,227469,32524,97152,30809,10000,100,10,1])
    (ts:=[(306456,[299768,152615,280125,160050,177978,288608,276395,258821,294068,73724,227469,32524,97152,30809,10000,100,10,1]),(105223,[105224,211375,139445,244605,153107,6102,45147,96090,108524,238209,269390,227688,163300,80629,1000,10,1]),(94423,[213464,4487,247138,72282,30993,278316,5131,1633,100000,100,10,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime113,prime113,by simp⟩
  · decide +kernel
theorem prime324997 : Nat.Prime 324997 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,7,53,73]) (top:=[324996,7433,321280,312085,180752,56368,231135,202697,109868,310204,234874,65029,313601,199291,512,16,4,2,1])
    (ts:=[(324996,[7433,321280,312085,180752,56368,231135,202697,109868,310204,234874,65029,313601,199291,512,16,4,2,1]),(288391,[288392,69909,149563,292185,292031,187982,48690,45987,171932,300708,243104,159482,8192,64,8,2,1]),(25676,[90964,213830,187895,30251,266844,115068,260383,202628,255619,245647,294340,2048,32,4,2,1]),(316548,[11985,213483,191868,169840,142986,54883,7597,263683,2048,32,4,2,1]),(143219,[83718,94638,288502,15715,321872,121620,202767,131072,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime7,prime53,prime73,by simp⟩
  · decide +kernel
theorem prime337021 : Nat.Prime 337021 := by
  apply lucas_by_trace (a:=10) (fs:=[2,2,3,5,41,137]) (top:=[337020,336200,51808,20901,154253,249353,15269,229889,250444,279828,240132,81500,139106,135708,249909,100000,100,10,1])
    (ts:=[(337020,[336200,51808,20901,154253,249353,15269,229889,250444,279828,240132,81500,139106,135708,249909,100000,100,10,1]),(305634,[305635,181890,319682,60565,78753,74804,78858,208206,305524,329239,169209,235468,176439,325958,1000,10,1]),(255063,[83528,240818,293736,86526,46931,320879,176543,281282,260918,182606,153793,177017,241784,10000,100,10,1]),(279111,[254082,196255,69697,217087,264277,81820,153069,153793,177017,241784,10000,100,10,1]),(78343,[310786,235542,152749,18714,151154,207070,80975,58693,10000,100,10,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime41,prime137,by simp⟩
  · decide +kernel
theorem prime22447 : Nat.Prime 22447 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,3,29,43]) (top:=[22446,22274,5769,19439,18669,8473,9174,9516,14850,6309,14155,243,9,3,1])
    (ts:=[(22446,[22274,5769,19439,18669,8473,9174,9516,14850,6309,14155,243,9,3,1]),(22187,[22188,22361,1760,15099,5672,6070,1317,1081,1758,2187,27,3,1]),(11803,[19626,11193,5660,17030,13214,15160,729,27,3,1]),(3227,[8616,8735,7063,6740,15822,6561,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime3,prime29,prime43,by simp⟩
  · decide +kernel
theorem prime359153 : Nat.Prime 359153 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,22447]) (top:=[359152,6833,52952,194261,99634,32827,72394,48448,319599,298665,39539,82166,202389,22078,59049,243,9,3,1])
    (ts:=[(359152,[6833,52952,194261,99634,32827,72394,48448,319599,298665,39539,82166,202389,22078,59049,243,9,3,1]),(307514,[6561,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime22447,by simp⟩
  · decide +kernel
theorem prime366997 : Nat.Prime 366997 := by
  apply lucas_by_trace (a:=14) (fs:=[2,2,3,7,17,257]) (top:=[366996,3089,63240,178674,206221,153902,321799,5599,131734,238221,349235,283421,171551,188219,263645,170827,196,14,1])
    (ts:=[(366996,[3089,63240,178674,206221,153902,321799,5599,131734,238221,349235,283421,171551,188219,263645,170827,196,14,1]),(234453,[234454,226761,218906,281622,241597,289351,322471,258132,189715,341745,211712,186275,90793,85365,2744,14,1]),(327698,[7036,35552,16882,325012,290837,156345,95806,144661,98728,169824,108157,21060,189596,2744,14,1]),(68412,[10857,315269,202250,314245,101495,227412,320004,90963,219950,301799,97474,170827,196,14,1]),(26616,[116763,95658,260872,283421,171551,188219,263645,170827,196,14,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime7,prime17,prime257,by simp⟩
  · decide +kernel
theorem prime369013 : Nat.Prime 369013 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,7,23,191]) (top:=[369012,360552,154149,45602,248619,123521,63247,228330,49220,292917,328995,97025,90527,129159,57277,7776,36,6,1])
    (ts:=[(369012,[360552,154149,45602,248619,123521,63247,228330,49220,292917,328995,97025,90527,129159,57277,7776,36,6,1]),(197403,[197404,73945,267995,112899,148004,318697,88910,124575,74899,268781,359375,315439,59379,279936,216,6,1]),(42753,[96325,111726,182376,33937,193726,327171,57352,354866,159883,273927,222369,343662,46656,216,6,1]),(169616,[21091,236806,274722,221369,230773,158654,320437,22045,47569,59379,279936,216,6,1]),(41998,[109827,339264,80381,268781,359375,315439,59379,279936,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime7,prime23,prime191,by simp⟩
  · decide +kernel
theorem prime373649 : Nat.Prime 373649 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,11,11,193]) (top:=[373648,1933,301810,37556,76354,24222,90441,300345,298363,194577,28746,15835,27092,148344,177147,243,9,3,1])
    (ts:=[(373648,[1933,301810,37556,76354,24222,90441,300345,298363,194577,28746,15835,27092,148344,177147,243,9,3,1]),(373117,[252587,23782,88044,301206,237077,278409,165738,323558,113551,334047,77086,6561,81,9,3,1]),(53519,[176390,56619,16831,161820,278983,302988,150245,2187,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime11,prime11,prime193,by simp⟩
  · decide +kernel
theorem prime388081 : Nat.Prime 388081 := by
  apply lucas_by_trace (a:=39) (fs:=[2,2,2,2,3,3,5,7,7,11]) (top:=[388080,881,301402,163262,6910,276234,264655,287933,148908,365970,362283,162393,79650,28795,309871,189407,1521,39,1])
    (ts:=[(388080,[881,301402,163262,6910,276234,264655,287933,148908,365970,362283,162393,79650,28795,309871,189407,1521,39,1]),(311158,[311159,243069,239962,14404,367659,212669,300546,112442,182421,354283,179562,135791,7858,131945,59319,39,1]),(332390,[121597,117349,20390,243299,59954,281172,87901,76812,149771,110439,239329,43421,50468,373036,1521,39,1]),(229519,[249438,310644,51660,17411,60665,246626,321498,94507,1894,185770,265702,183457,13334,59319,39,1]),(340213,[212097,17449,248894,367171,10937,165881,136360,121889,45137,365174,309588,100802,373036,1521,39,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime3,prime5,prime7,prime7,prime11,by simp⟩
  · decide +kernel
theorem prime400249 : Nat.Prime 400249 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,3,3,17,109]) (top:=[400248,390908,364055,9423,394510,150942,384041,32922,116930,385621,276642,186107,228578,374329,276532,117649,343,7,1])
    (ts:=[(400248,[390908,364055,9423,394510,150942,384041,32922,116930,385621,276642,186107,228578,374329,276532,117649,343,7,1]),(379680,[379681,384740,305899,94927,134684,103365,267363,227482,374065,146196,335941,116503,340490,161315,2401,49,7,1]),(111966,[67059,241171,78310,58565,383310,59856,87154,292953,155865,187343,96683,16807,49,7,1]),(70963,[189625,216955,202297,251046,254752,46117,204924,341851,23045,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime3,prime3,prime17,prime109,by simp⟩
  · decide +kernel
theorem prime401017 : Nat.Prime 401017 := by
  apply lucas_by_trace (a:=13) (fs:=[2,2,2,3,7,7,11,31]) (top:=[401016,397788,350021,4126,31388,224179,383138,336686,210543,197010,360606,369096,88030,20375,365998,14605,2197,13,1])
    (ts:=[(401016,[397788,350021,4126,31388,224179,383138,336686,210543,197010,360606,369096,88030,20375,365998,14605,2197,13,1]),(191228,[191229,310049,191375,34883,43456,49514,106640,194352,244849,360572,273926,152956,359756,62143,28561,169,13,1]),(339602,[181373,27373,136743,354809,363356,239909,144108,1733,114801,229424,250988,346787,14605,2197,13,1]),(133029,[370910,85532,197130,99021,311900,386961,103842,352428,143638,393103,265641,62143,28561,169,13,1]),(289896,[105252,183724,224678,148020,42614,23746,216977,39441,264875,365998,14605,2197,13,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime7,prime7,prime11,prime31,by simp⟩
  · decide +kernel
theorem prime359 : Nat.Prime 359 := by
  apply lucas_by_trace (a:=7) (fs:=[2,179]) (top:=[358,271,180,170,336,293,49,7,1])
    (ts:=[(358,[271,180,170,336,293,49,7,1]),(49,[7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime179,by simp⟩
  · decide +kernel
theorem prime719 : Nat.Prime 719 := by
  apply lucas_by_trace (a:=11) (fs:=[2,359]) (top:=[718,705,674,363,130,275,714,121,11,1])
    (ts:=[(718,[705,674,363,130,275,714,121,11,1]),(121,[11,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime359,by simp⟩
  · decide +kernel
theorem prime1439 : Nat.Prime 1439 := by
  apply lucas_by_trace (a:=7) (fs:=[2,719]) (top:=[1438,269,1018,198,957,135,1160,978,49,7,1])
    (ts:=[(1438,[269,1018,198,957,135,1160,978,49,7,1]),(49,[7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime719,by simp⟩
  · decide +kernel
theorem prime2879 : Nat.Prime 2879 := by
  apply lucas_by_trace (a:=7) (fs:=[2,1439]) (top:=[2878,2713,1526,1512,1569,684,2725,753,2412,49,7,1])
    (ts:=[(2878,[2713,1526,1512,1569,684,2725,753,2412,49,7,1]),(49,[7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime1439,by simp⟩
  · decide +kernel
theorem prime403061 : Nat.Prime 403061 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,5,7,2879]) (top:=[403060,5749,191995,75764,114241,255220,316203,327243,347486,227022,341918,360195,193225,260110,128380,729,27,3,1])
    (ts:=[(403060,[5749,191995,75764,114241,255220,316203,327243,347486,227022,341918,360195,193225,260110,128380,729,27,3,1]),(140578,[98213,243655,70951,121687,392394,21830,183307,375906,289698,78947,125456,236604,19683,81,9,3,1]),(20005,[235437,35048,389055,226530,99599,397463,254584,45933,305021,175147,109738,349298,2187,27,3,1]),(193753,[285982,175711,160643,6561,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime7,prime2879,by simp⟩
  · decide +kernel
theorem prime412109 : Nat.Prime 412109 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,269,383]) (top:=[412108,407220,2444,115179,186514,77151,336351,108777,150072,144321,363323,16996,58330,173603,4096,64,8,2,1])
    (ts:=[(412108,[407220,2444,115179,186514,77151,336351,108777,150072,144321,363323,16996,58330,173603,4096,64,8,2,1]),(399548,[154681,203284,293741,155072,316373,146428,2048,32,4,2,1]),(135650,[209662,330020,115287,395701,346705,65536,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime269,prime383,by simp⟩
  · decide +kernel
theorem prime1103 : Nat.Prime 1103 := by
  apply lucas_by_trace (a:=5) (fs:=[2,19,29]) (top:=[1102,21,269,174,286,485,163,625,25,5,1])
    (ts:=[(1102,[21,269,174,286,485,163,625,25,5,1]),(749,[490,48,915,125,5,1]),(64,[1095,815,625,25,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime19,prime29,by simp⟩
  · decide +kernel
theorem prime6619 : Nat.Prime 6619 := by
  apply lucas_by_trace (a:=2) (fs:=[2,3,1103]) (top:=[6618,4819,4523,2831,2767,3991,979,2721,4096,64,8,2,1])
    (ts:=[(6618,[4819,4523,2831,2767,3991,979,2721,4096,64,8,2,1]),(6049,[6050,6564,2787,3728,3554,3162,5311,256,16,4,2,1]),(64,[8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime1103,by simp⟩
  · decide +kernel
theorem prime423617 : Nat.Prime 423617 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,2,2,6619]) (top:=[423616,6701,131821,180489,198161,196744,234799,79278,270315,156737,68732,134134,358559,386467,107824,729,27,3,1])
    (ts:=[(423616,[6701,131821,180489,198161,196744,234799,79278,270315,156737,68732,134134,358559,386467,107824,729,27,3,1]),(3950,[87414,261404,6561,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime6619,by simp⟩
  · decide +kernel
theorem prime3463 : Nat.Prime 3463 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,577]) (top:=[3462,245,3225,1041,3167,956,1741,1343,729,27,3,1])
    (ts:=[(3462,[245,3225,1041,3167,956,1741,1343,729,27,3,1]),(367,[368,123,533,1048,1718,827,2368,81,9,3,1]),(729,[27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime577,by simp⟩
  · decide +kernel
theorem prime429413 : Nat.Prime 429413 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,31,3463]) (top:=[429412,425592,1910,351243,129108,341410,4165,119118,402156,34687,1233,412559,117782,120436,8192,64,8,2,1])
    (ts:=[(429412,[425592,1910,351243,129108,341410,4165,119118,402156,34687,1233,412559,117782,120436,8192,64,8,2,1]),(415483,[326613,387696,269547,276666,313911,157824,159749,41715,240872,8192,64,8,2,1]),(221524,[373128,418648,32768,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime31,prime3463,by simp⟩
  · decide +kernel
theorem prime691 : Nat.Prime 691 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,5,23]) (top:=[690,169,678,654,40,314,243,9,3,1])
    (ts:=[(690,[169,678,654,40,314,243,9,3,1]),(437,[438,84,414,558,114,27,3,1]),(132,[371,530,555,342,81,9,3,1]),(271,[292,114,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime5,prime23,by simp⟩
  · decide +kernel
theorem prime8293 : Nat.Prime 8293 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,691]) (top:=[8292,531,8027,4247,4067,3418,4085,6010,7485,256,16,4,2,1])
    (ts:=[(8292,[531,8027,4247,4067,3418,4085,6010,7485,256,16,4,2,1]),(6242,[6243,2698,4088,3933,4069,1668,7316,1024,32,4,2,1]),(4096,[64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime691,by simp⟩
  · decide +kernel
theorem prime431237 : Nat.Prime 431237 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,13,8293]) (top:=[431236,6761,427856,381741,13066,390148,267310,359141,357361,323181,78352,214402,253777,267129,8192,64,8,2,1])
    (ts:=[(431236,[6761,427856,381741,13066,390148,267310,359141,357361,323181,78352,214402,253777,267129,8192,64,8,2,1]),(145810,[17892,115278,285925,116446,154669,250692,273107,101472,189422,278013,65536,256,16,4,2,1]),(253777,[267129,8192,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime13,prime8293,by simp⟩
  · decide +kernel
theorem prime431521 : Nat.Prime 431521 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,2,2,3,5,29,31]) (top:=[431520,430592,38106,212798,2227,246909,62501,250737,203829,58222,403694,107224,197227,59101,31798,117649,343,7,1])
    (ts:=[(431520,[430592,38106,212798,2227,246909,62501,250737,203829,58222,403694,107224,197227,59101,31798,117649,343,7,1]),(216629,[216630,159555,319213,173647,392717,386154,314443,115793,382044,96850,419210,65608,399302,155028,2401,49,7,1]),(246907,[105789,424469,115226,230661,296615,80410,5658,359468,408448,333625,264734,315961,260515,16807,49,7,1]),(251624,[169186,148690,401805,31069,140479,386917,406353,243632,421677,222586,392022,343,7,1]),(93809,[351346,13135,340117,381300,394941,54686,98547,170661,413707,31798,117649,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime3,prime5,prime29,prime31,by simp⟩
  · decide +kernel
theorem prime437881 : Nat.Prime 437881 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,5,41,89]) (top:=[437880,430572,145757,339473,433137,253330,92289,127758,46619,100366,415666,177945,193332,38917,395180,117649,343,7,1])
    (ts:=[(437880,[430572,145757,339473,433137,253330,92289,127758,46619,100366,415666,177945,193332,38917,395180,117649,343,7,1]),(158235,[158236,95894,33678,90985,160209,41710,116648,165449,387172,430116,416737,383883,376934,72348,2401,49,7,1]),(317303,[335054,303613,307295,419110,432080,284559,329395,221233,344057,153135,205803,356388,42004,16807,49,7,1]),(193908,[43636,99067,427689,391348,363996,70417,306961,404727,113467,42004,16807,49,7,1]),(161496,[255128,327562,271007,143018,421995,192164,307569,78764,68555,2401,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime41,prime89,by simp⟩
  · decide +kernel
theorem prime13901 : Nat.Prime 13901 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,5,5,139]) (top:=[13900,3747,1874,9887,6316,1294,5868,5211,3573,8192,64,8,2,1])
    (ts:=[(13900,[3747,1874,9887,6316,1294,5868,5211,3573,8192,64,8,2,1]),(12228,[763,13475,1879,401,8036,11684,12002,1024,32,4,2,1]),(5453,[8145,11319,4096,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime5,prime139,by simp⟩
  · decide +kernel
theorem prime444833 : Nat.Prime 444833 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,2,13901]) (top:=[444832,440944,59303,109027,367356,123683,754,32403,109704,249232,278824,302512,169981,185356,259824,729,27,3,1])
    (ts:=[(444832,[440944,59303,109027,367356,123683,754,32403,109704,249232,278824,302512,169981,185356,259824,729,27,3,1]),(113375,[342753,6561,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime13901,by simp⟩
  · decide +kernel
theorem prime1193 : Nat.Prime 1193 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,149]) (top:=[1192,186,524,226,388,897,595,81,9,3,1])
    (ts:=[(1192,[186,524,226,388,897,595,81,9,3,1]),(596,[81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime149,by simp⟩
  · decide +kernel
theorem prime59651 : Nat.Prime 59651 := by
  apply lucas_by_trace (a:=2) (fs:=[2,5,5,1193]) (top:=[59650,49877,22391,4392,38888,6520,37325,42727,44247,45666,11912,16384,128,8,2,1])
    (ts:=[(59650,[49877,22391,4392,38888,6520,37325,42727,44247,45666,11912,16384,128,8,2,1]),(35031,[7305,15279,54134,11244,13382,56256,5005,24390,37468,2048,32,4,2,1]),(32334,[30570,4096,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime5,prime5,prime1193,by simp⟩
  · decide +kernel
theorem prime477209 : Nat.Prime 477209 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,59651]) (top:=[477208,471948,39309,302627,441783,459871,151218,297093,64890,442592,439360,388166,75205,14427,10879,2187,27,3,1])
    (ts:=[(477208,[471948,39309,302627,441783,459871,151218,297093,64890,442592,439360,388166,75205,14427,10879,2187,27,3,1]),(6561,[81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime59651,by simp⟩
  · decide +kernel
theorem prime7103 : Nat.Prime 7103 := by
  apply lucas_by_trace (a:=5) (fs:=[2,53,67]) (top:=[7102,6148,6388,6619,299,196,7089,5081,2854,1419,125,5,1])
    (ts:=[(7102,[6148,6388,6619,299,196,7089,5081,2854,1419,125,5,1]),(7001,[1953,394,1600,7063,625,25,5,1]),(489,[3693,5278,2854,1419,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime53,prime67,by simp⟩
  · decide +kernel
theorem prime511417 : Nat.Prime 511417 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,3,3,7103]) (top:=[511416,502776,463626,494652,223225,34498,68362,333356,2726,55371,194475,259011,19526,450086,302901,78125,125,5,1])
    (ts:=[(511416,[502776,463626,494652,223225,34498,68362,333356,2726,55371,194475,259011,19526,450086,302901,78125,125,5,1]),(351554,[351555,472551,241367,177552,209183,120655,231719,125863,465020,268683,223569,244335,444175,48702,3125,25,5,1]),(231049,[122000,17767,418874,625,25,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime3,prime7103,by simp⟩
  · decide +kernel
theorem prime571381 : Nat.Prime 571381 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,89,107]) (top:=[571380,1069,535,348463,366998,125400,469896,550049,1064,443170,282094,346903,60636,156657,131072,256,16,4,2,1])
    (ts:=[(571380,[1069,535,348463,366998,125400,469896,550049,1064,443170,282094,346903,60636,156657,131072,256,16,4,2,1]),(272451,[272452,154191,212787,524432,178631,488747,384601,55474,385487,385738,269154,6209,389274,2048,32,4,2,1]),(430505,[228807,246847,90669,49291,466428,100992,7895,349079,280516,246782,322103,514574,8192,64,8,2,1]),(544352,[382091,211163,128897,248671,343683,337704,99344,414334,4096,64,8,2,1]),(294701,[515345,168863,313627,31538,411969,400046,53761,477195,1024,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime89,prime107,by simp⟩
  · decide +kernel
theorem prime4567 : Nat.Prime 4567 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,761]) (top:=[4566,2303,2772,3411,663,2775,1639,3671,1994,81,9,3,1])
    (ts:=[(4566,[2303,2772,3411,663,2775,1639,3671,1994,81,9,3,1]),(3454,[3455,1152,716,1121,4425,4464,3601,243,9,3,1]),(729,[27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime761,by simp⟩
  · decide +kernel
theorem prime18269 : Nat.Prime 18269 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,4567]) (top:=[18268,17285,9626,13739,15088,3346,2357,8050,6045,3189,256,16,4,2,1])
    (ts:=[(18268,[17285,9626,13739,15088,3346,2357,8050,6045,3189,256,16,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime4567,by simp⟩
  · decide +kernel
theorem prime584609 : Nat.Prime 584609 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,2,18269]) (top:=[584608,10201,584508,272086,172132,6552,138561,328551,239678,16270,20602,141000,150220,196575,526183,6561,81,9,3,1])
    (ts:=[(584608,[10201,584508,272086,172132,6552,138561,328551,239678,16270,20602,141000,150220,196575,526183,6561,81,9,3,1]),(526933,[370264,6561,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime18269,by simp⟩
  · decide +kernel
theorem prime590921 : Nat.Prime 590921 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,5,11,17,79]) (top:=[590920,6961,192283,354520,523657,289209,25416,370205,305361,214794,404261,442809,139194,229215,367234,19683,81,9,3,1])
    (ts:=[(590920,[6961,192283,354520,523657,289209,25416,370205,305361,214794,404261,442809,139194,229215,367234,19683,81,9,3,1]),(374758,[294155,413166,446608,439827,131445,260934,97752,135416,156672,493706,130033,363450,55601,2187,27,3,1]),(180636,[389094,397346,182533,574825,171226,119856,42966,234687,536831,528230,237357,412481,729,27,3,1]),(569725,[8134,406156,75038,48158,210817,81742,561595,322908,482064,271121,500409,6561,81,9,3,1]),(571711,[230915,337337,373680,34457,93697,299276,390099,499429,55601,2187,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime5,prime11,prime17,prime79,by simp⟩
  · decide +kernel
theorem prime637321 : Nat.Prime 637321 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,5,47,113]) (top:=[637320,1129,517373,136047,359861,533971,371856,495778,455981,284772,529845,372973,502944,499275,199317,202384,2401,49,7,1])
    (ts:=[(637320,[1129,517373,136047,359861,533971,371856,495778,455981,284772,529845,372973,502944,499275,199317,202384,2401,49,7,1]),(38427,[38428,591066,624675,430128,553046,611528,247724,54463,206916,203070,386034,154043,494180,587044,117649,343,7,1]),(522672,[454903,164582,310657,43592,359008,380236,306934,287028,504751,576681,350595,174595,599977,186222,343,7,1]),(424222,[21237,352674,521546,533872,36797,20505,433357,440980,272655,285382,117649,343,7,1]),(258883,[322015,438653,263409,530477,324639,340256,514510,172384,357001,16807,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime47,prime113,by simp⟩
  · decide +kernel
theorem prime1031 : Nat.Prime 1031 := by
  apply lucas_by_trace (a:=14) (fs:=[2,5,103]) (top:=[1030,492,348,506,104,396,191,269,196,14,1])
    (ts:=[(1030,[492,348,506,104,396,191,269,196,14,1]),(264,[513,986,67,860,143,682,14,1]),(320,[673,196,14,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime5,prime103,by simp⟩
  · decide +kernel
theorem prime655717 : Nat.Prime 655717 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,53,1031]) (top:=[655716,651588,653653,349905,77807,310158,65637,412293,367072,236546,565708,237476,13191,116440,392859,1024,32,4,2,1])
    (ts:=[(655716,[651588,653653,349905,77807,310158,65637,412293,367072,236546,565708,237476,13191,116440,392859,1024,32,4,2,1]),(377232,[377233,263053,650066,189049,318466,262917,199254,482242,467224,368119,649250,463962,225730,8192,64,8,2,1]),(330078,[108926,547878,502971,172230,158178,461985,250370,301375,384291,4096,64,8,2,1]),(260678,[141427,118738,334454,58220,524288,512,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime53,prime1031,by simp⟩
  · decide +kernel
theorem prime684473 : Nat.Prime 684473 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,67,1277]) (top:=[684472,675040,546168,224731,376932,423156,682512,650843,219780,44193,21191,175007,164432,455060,78939,59049,243,9,3,1])
    (ts:=[(684472,[675040,546168,224731,376932,423156,682512,650843,219780,44193,21191,175007,164432,455060,78939,59049,243,9,3,1]),(97577,[46977,434019,358822,158943,34324,51250,120334,430825,26313,19683,81,9,3,1]),(488981,[393757,285062,570784,212787,609395,6561,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime67,prime1277,by simp⟩
  · decide +kernel
theorem prime1307 : Nat.Prime 1307 := by
  apply lucas_by_trace (a:=2) (fs:=[2,653]) (top:=[1306,1114,1138,105,344,362,1024,32,4,2,1])
    (ts:=[(1306,[1114,1138,105,344,362,1024,32,4,2,1]),(4,[2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime653,by simp⟩
  · decide +kernel
theorem prime684869 : Nat.Prime 684869 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,131,1307]) (top:=[684868,2617,591874,501943,86933,483302,245259,344211,181975,294495,596163,142339,449641,237422,116322,59049,243,9,3,1])
    (ts:=[(684868,[2617,591874,501943,86933,483302,245259,344211,181975,294495,596163,142339,449641,237422,116322,59049,243,9,3,1]),(650656,[620948,58570,504985,608237,86309,582636,535720,116322,59049,243,9,3,1]),(342271,[16603,449726,22096,634324,584843,6561,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime131,prime1307,by simp⟩
  · decide +kernel
theorem prime2293 : Nat.Prime 2293 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,191]) (top:=[2292,1693,847,1069,2252,122,371,256,16,4,2,1])
    (ts:=[(2292,[1693,847,1069,2252,122,371,256,16,4,2,1]),(1303,[1304,2180,2042,2131,814,2048,32,4,2,1]),(1803,[64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime191,by simp⟩
  · decide +kernel
theorem prime687901 : Nat.Prime 687901 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,5,5,2293]) (top:=[687900,9161,530866,668655,384877,340167,421714,350783,277508,682111,2488,294321,666011,369238,371901,618789,7776,36,6,1])
    (ts:=[(687900,[9161,530866,668655,384877,340167,421714,350783,277508,682111,2488,294321,666011,369238,371901,618789,7776,36,6,1]),(157382,[157383,63994,444563,637706,342497,546117,105737,186893,234299,448952,505481,149796,165194,205630,46656,216,6,1]),(181332,[232257,140147,378021,148357,635104,607089,584118,659076,374777,336135,641318,48460,390416,303814,1296,36,6,1]),(643104,[232588,307612,205169,296956,447082,1296,36,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime5,prime2293,by simp⟩
  · decide +kernel
theorem prime697381 : Nat.Prime 697381 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,5,59,197]) (top:=[697380,1181,166647,277123,498274,111960,623911,481271,460465,693234,62298,685248,154420,658683,252046,491410,7776,36,6,1])
    (ts:=[(697380,[1181,166647,277123,498274,111960,623911,481271,460465,693234,62298,685248,154420,658683,252046,491410,7776,36,6,1]),(573103,[573104,322308,622753,382398,203260,640839,8635,417919,624495,609498,514082,259390,621143,158507,279936,216,6,1]),(317288,[500686,347519,326954,680774,364068,168218,41155,416934,357984,244328,203064,380353,65843,284854,1296,36,6,1]),(14914,[389918,99903,309836,119175,230259,211367,555835,58824,7703,158936,7776,36,6,1]),(298077,[188560,496541,566377,120279,615817,275692,219754,142648,46656,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime59,prime197,by simp⟩
  · decide +kernel
theorem prime174799 : Nat.Prime 174799 := by
  apply lucas_by_trace (a:=6) (fs:=[2,3,3,3,3,13,83]) (top:=[174798,6533,95885,95154,21779,86154,734,31542,89266,110062,113584,101185,99101,160521,7776,36,6,1])
    (ts:=[(174798,[6533,95885,95154,21779,86154,734,31542,89266,110062,113584,101185,99101,160521,7776,36,6,1]),(52481,[52482,97265,25143,150922,171657,124224,46196,23786,29707,135637,112643,24406,105137,216,6,1]),(45616,[97061,151188,153341,64616,117450,140932,46863,169104,95384,62334,46656,216,6,1]),(109629,[149092,105427,66010,20364,24639,28163,4621,106425,1296,36,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime3,prime3,prime3,prime13,prime83,by simp⟩
  · decide +kernel
theorem prime699197 : Nat.Prime 699197 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,174799]) (top:=[699196,8609,4305,387094,456022,439349,615426,155079,172680,298919,322034,232777,78402,192721,698758,1024,32,4,2,1])
    (ts:=[(699196,[8609,4305,387094,456022,439349,615426,155079,172680,298919,322034,232777,78402,192721,698758,1024,32,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime174799,by simp⟩
  · decide +kernel
theorem prime710849 : Nat.Prime 710849 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,2,2,2,2,29,383]) (top:=[710848,704428,226907,684424,195598,376393,260524,57584,155024,65575,228661,617114,274737,431584,138425,44011,7776,36,6,1])
    (ts:=[(710848,[704428,226907,684424,195598,376393,260524,57584,155024,65575,228661,617114,274737,431584,138425,44011,7776,36,6,1]),(204031,[301192,422867,626953,312054,187399,156943,321864,340194,605550,7357,264066,7776,36,6,1]),(224393,[45935,501883,634210,451596,394599,618974,170336,279936,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime29,prime383,by simp⟩
  · decide +kernel
theorem prime1223 : Nat.Prime 1223 := by
  apply lucas_by_trace (a:=5) (fs:=[2,13,47]) (top:=[1222,574,272,396,602,180,1217,625,25,5,1])
    (ts:=[(1222,[574,272,396,602,180,1217,625,25,5,1]),(803,[57,1207,1073,679,25,5,1]),(446,[1142,949,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime13,prime47,by simp⟩
  · decide +kernel
theorem prime61151 : Nat.Prime 61151 := by
  apply lucas_by_trace (a:=31) (fs:=[2,5,5,1223]) (top:=[61150,2206,51647,36803,14547,44809,40506,41745,26060,43819,31337,35897,45399,29791,31,1])
    (ts:=[(61150,[2206,51647,36803,14547,44809,40506,41745,26060,43819,31337,35897,45399,29791,31,1]),(7098,[37919,51933,2780,33371,55943,3166,19507,19077,8017,30900,10483,961,31,1]),(46664,[60462,40635,19218,29791,31,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime5,prime5,prime1223,by simp⟩
  · decide +kernel
theorem prime733813 : Nat.Prime 733813 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,3,61151]) (top:=[733812,7369,19258,723426,731421,164742,14868,274775,258359,659348,9102,30153,100049,578677,402237,396467,3125,25,5,1])
    (ts:=[(733812,[7369,19258,723426,731421,164742,14868,274775,258359,659348,9102,30153,100049,578677,402237,396467,3125,25,5,1]),(340437,[340438,226394,26326,313076,60249,565091,706244,465535,281242,149629,500849,174253,691526,392904,78125,125,5,1]),(514709,[15625,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime61151,by simp⟩
  · decide +kernel
theorem prime91757 : Nat.Prime 91757 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,7,29,113]) (top:=[91756,72857,55328,54336,42913,6758,20877,34755,54959,22325,70433,65239,2048,32,4,2,1])
    (ts:=[(91756,[72857,55328,54336,42913,6758,20877,34755,54959,22325,70433,65239,2048,32,4,2,1]),(18597,[86040,46936,9585,71230,83333,64623,14699,23238,63127,4096,64,8,2,1]),(76184,[82112,86753,73880,38498,52532,51688,77442,4096,64,8,2,1]),(7725,[90704,78190,53228,11619,63127,4096,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime7,prime29,prime113,by simp⟩
  · decide +kernel
theorem prime734057 : Nat.Prime 734057 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,91757]) (top:=[734056,725236,464102,357143,503494,357729,530300,353082,541386,411370,695516,457080,371599,653847,122859,177147,243,9,3,1])
    (ts:=[(734056,[725236,464102,357143,503494,357729,530300,353082,541386,411370,695516,457080,371599,653847,122859,177147,243,9,3,1]),(6561,[81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime91757,by simp⟩
  · decide +kernel
theorem prime853 : Nat.Prime 853 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,71]) (top:=[852,333,686,757,795,515,64,8,2,1])
    (ts:=[(852,[333,686,757,795,515,64,8,2,1]),(632,[633,235,159,563,256,16,4,2,1]),(684,[64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime71,by simp⟩
  · decide +kernel
theorem prime3413 : Nat.Prime 3413 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,853]) (top:=[3412,1942,2678,163,1006,1508,2458,1366,64,8,2,1])
    (ts:=[(3412,[1942,2678,163,1006,1508,2458,1366,64,8,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime853,by simp⟩
  · decide +kernel
theorem prime6827 : Nat.Prime 6827 := by
  apply lucas_by_trace (a:=2) (fs:=[2,3413]) (top:=[6826,2578,2425,2869,3677,3088,2283,6281,1365,64,8,2,1])
    (ts:=[(6826,[2578,2425,2869,3677,3088,2283,6281,1365,64,8,2,1]),(4,[2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3413,by simp⟩
  · decide +kernel
theorem prime791933 : Nat.Prime 791933 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,29,6827]) (top:=[791932,5189,615802,458443,749585,122510,233267,565167,727982,545084,662716,287456,328827,213454,94892,531441,729,27,3,1])
    (ts:=[(791932,[5189,615802,458443,749585,122510,233267,565167,727982,545084,662716,287456,328827,213454,94892,531441,729,27,3,1]),(790554,[337056,485850,682192,337755,205625,168434,664024,292229,393677,62095,10457,729,27,3,1]),(402084,[631551,92699,31371,2187,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime29,prime6827,by simp⟩
  · decide +kernel
theorem prime802589 : Nat.Prime 802589 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,283,709]) (top:=[802588,2833,801172,147758,695499,283880,446192,115802,708941,456383,655230,754167,384625,585385,725436,4096,64,8,2,1])
    (ts:=[(802588,[2833,801172,147758,695499,283880,446192,115802,708941,456383,655230,754167,384625,585385,725436,4096,64,8,2,1]),(654193,[176523,417825,307151,83760,645017,187072,181359,2048,32,4,2,1]),(724386,[257245,540350,464150,773062,100689,131072,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime283,prime709,by simp⟩
  · decide +kernel
theorem prime587 : Nat.Prime 587 := by
  apply lucas_by_trace (a:=2) (fs:=[2,293]) (top:=[586,397,403,151,342,512,16,4,2,1])
    (ts:=[(586,[397,403,151,342,512,16,4,2,1]),(4,[2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime293,by simp⟩
  · decide +kernel
theorem prime821801 : Nat.Prime 821801 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,5,5,7,587]) (top:=[821800,813592,763691,330519,489260,314752,791839,638695,516534,559954,378761,275830,695255,39999,273229,531441,729,27,3,1])
    (ts:=[(821800,[813592,763691,330519,489260,314752,791839,638695,516534,559954,378761,275830,695255,39999,273229,531441,729,27,3,1]),(728023,[133780,274702,564719,274245,177540,815773,74996,236973,430544,461869,522569,243038,704559,59049,243,9,3,1]),(444433,[383557,318249,718598,106501,783701,355906,712661,225923,238818,703038,366907,802775,673964,2187,27,3,1]),(185411,[698332,546672,600604,555013,809419,470075,59049,243,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime5,prime5,prime7,prime587,by simp⟩
  · decide +kernel
theorem prime30181 : Nat.Prime 30181 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,503]) (top:=[30180,25436,27809,16987,22368,10649,6525,12833,25198,11284,16384,128,8,2,1])
    (ts:=[(30180,[25436,27809,16987,22368,10649,6525,12833,25198,11284,16384,128,8,2,1]),(6929,[6930,10996,26426,910,13146,7111,1236,25674,11211,512,16,4,2,1]),(6213,[22984,417,23631,12779,17342,26873,23267,28471,2048,32,4,2,1]),(10249,[22568,2587,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime503,by simp⟩
  · decide +kernel
theorem prime845069 : Nat.Prime 845069 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,7,30181]) (top:=[845068,7001,736982,67239,272182,352963,225246,476479,397129,192795,443903,730862,320176,315366,458249,531441,729,27,3,1])
    (ts:=[(845068,[7001,736982,67239,272182,352963,225246,476479,397129,192795,443903,730862,320176,315366,458249,531441,729,27,3,1]),(705777,[150067,516068,170666,303626,529724,50188,488398,160135,390615,94194,129138,780202,557624,2187,27,3,1]),(541757,[557624,2187,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime7,prime30181,by simp⟩
  · decide +kernel
theorem prime4447 : Nat.Prime 4447 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,3,13,19]) (top:=[4446,4370,3615,3896,1043,3595,2684,3730,2114,81,9,3,1])
    (ts:=[(4446,[4370,3615,3896,1043,3595,2684,3730,2114,81,9,3,1]),(115,[116,4408,2986,2962,3500,2053,3714,243,9,3,1]),(1184,[2232,3513,4051,4181,1238,243,9,3,1]),(1509,[4092,1257,2445,2444,2187,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime3,prime13,prime19,by simp⟩
  · decide +kernel
theorem prime17789 : Nat.Prime 17789 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,4447]) (top:=[17788,12439,6220,5896,9141,4891,10367,11979,122,6549,256,16,4,2,1])
    (ts:=[(17788,[12439,6220,5896,9141,4891,10367,11979,122,6549,256,16,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime4447,by simp⟩
  · decide +kernel
theorem prime853873 : Nat.Prime 853873 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,2,3,17789]) (top:=[853872,845924,147403,380115,745156,536506,361714,386906,751638,678956,199248,436561,119312,39682,486251,518608,15625,125,5,1])
    (ts:=[(853872,[845924,147403,380115,745156,536506,361714,386906,751638,678956,199248,436561,119312,39682,486251,518608,15625,125,5,1]),(170454,[170455,696268,65587,781832,762811,163301,306558,128599,544046,494005,575710,284306,309644,512133,390625,625,25,5,1]),(295162,[463464,786820,15625,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime17789,by simp⟩
  · decide +kernel
theorem prime227 : Nat.Prime 227 := by
  apply lucas_by_trace (a:=2) (fs:=[2,113]) (top:=[226,121,11,40,128,8,2,1])
    (ts:=[(226,[121,11,40,128,8,2,1]),(4,[2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime113,by simp⟩
  · decide +kernel
theorem prime926161 : Nat.Prime 926161 := by
  apply lucas_by_trace (a:=14) (fs:=[2,2,2,2,3,5,17,227]) (top:=[926160,1361,559025,140294,568947,424228,177565,886314,278195,55903,175527,527462,499585,830769,903532,308437,757311,2744,14,1])
    (ts:=[(926160,[1361,559025,140294,568947,424228,177565,886314,278195,55903,175527,527462,499585,830769,903532,308437,757311,2744,14,1]),(451826,[451827,35718,621268,350755,33438,692115,638002,602580,391982,415071,858862,382395,214156,538119,247196,38416,196,14,1]),(805794,[360611,29793,683750,286436,666597,663753,117566,394316,312034,527709,218218,865005,465984,290044,537824,196,14,1]),(91755,[794907,234072,834537,293894,840896,906300,651507,26468,752472,345588,401536,352803,120248,2744,14,1]),(508792,[441544,49611,808020,398214,462270,73249,884972,613474,757311,2744,14,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime5,prime17,prime227,by simp⟩
  · decide +kernel
theorem prime1039 : Nat.Prime 1039 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,173]) (top:=[1038,440,371,534,471,951,327,81,9,3,1])
    (ts:=[(1038,[440,371,534,471,951,327,81,9,3,1]),(140,[141,740,381,435,865,243,9,3,1]),(729,[27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime173,by simp⟩
  · decide +kernel
theorem prime4157 : Nat.Prime 4157 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,1039]) (top:=[4156,1761,881,778,1257,1528,623,3181,256,16,4,2,1])
    (ts:=[(4156,[1761,881,778,1257,1528,623,3181,256,16,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime1039,by simp⟩
  · decide +kernel
theorem prime931169 : Nat.Prime 931169 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,2,7,4157]) (top:=[931168,923820,819274,648408,218471,68708,359092,582137,792227,549842,800927,223744,799857,752003,73381,127124,2187,27,3,1])
    (ts:=[(931168,[923820,819274,648408,218471,68708,359092,582137,792227,549842,800927,223744,799857,752003,73381,127124,2187,27,3,1]),(107367,[441803,237856,667350,608299,107933,381074,693319,17598,220432,508606,558321,356847,212947,6561,81,9,3,1]),(249701,[266619,752003,73381,127124,2187,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime7,prime4157,by simp⟩
  · decide +kernel
theorem prime8837 : Nat.Prime 8837 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,47,47]) (top:=[8836,8743,4465,8661,1983,8072,8207,7713,7354,256,16,4,2,1])
    (ts:=[(8836,[8743,4465,8661,1983,8072,8207,7713,7354,256,16,4,2,1]),(3360,[4835,346,2295,2048,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime47,prime47,by simp⟩
  · decide +kernel
theorem prime123719 : Nat.Prime 123719 := by
  apply lucas_by_trace (a:=7) (fs:=[2,7,8837]) (top:=[123718,86840,54806,108940,48243,24880,71904,30430,65245,37892,3361,13518,28569,81229,343,7,1])
    (ts:=[(123718,[86840,54806,108940,48243,24880,71904,30430,65245,37892,3361,13518,28569,81229,343,7,1]),(77346,[43460,109104,95196,13164,109496,33400,119280,34749,42340,38972,73727,2401,49,7,1]),(92452,[81229,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime7,prime8837,by simp⟩
  · decide +kernel
theorem prime989753 : Nat.Prime 989753 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,123719]) (top:=[989752,983952,246696,892561,951137,45850,113650,356464,747847,196088,285760,390299,407498,323602,121676,492365,2187,27,3,1])
    (ts:=[(989752,[983952,246696,892561,951137,45850,113650,356464,747847,196088,285760,390299,407498,323602,121676,492365,2187,27,3,1]),(6561,[81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime123719,by simp⟩
  · decide +kernel
theorem prime4519 : Nat.Prime 4519 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,3,251]) (top:=[4518,802,3444,2791,3516,2253,1325,700,2042,81,9,3,1])
    (ts:=[(4518,[802,3444,2791,3516,2253,1325,700,2042,81,9,3,1]),(1056,[1057,2660,144,4507,4226,4172,906,243,9,3,1]),(2100,[1607,81,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime3,prime251,by simp⟩
  · decide +kernel
theorem prime994181 : Nat.Prime 994181 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,5,11,4519]) (top:=[994180,9029,989666,979561,961353,661429,492754,275615,946585,933212,203879,467717,578527,67998,26344,32768,128,8,2,1])
    (ts:=[(994180,[9029,989666,979561,961353,661429,492754,275615,946585,933212,203879,467717,578527,67998,26344,32768,128,8,2,1]),(718369,[643967,490714,151361,446382,178125,388757,93813,705314,625950,88733,485363,340310,870320,4096,64,8,2,1]),(502408,[174978,658321,83576,716466,197762,429867,161138,197743,712410,453378,145542,217580,2048,32,4,2,1]),(451368,[363877,809897,3293,8192,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime11,prime4519,by simp⟩
  · decide +kernel
theorem prime1000777 : Nat.Prime 1000777 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,3,7,7,23,37]) (top:=[1000776,5101,405635,991769,453272,503954,870497,670449,753285,70054,720146,289691,293873,552558,102886,885064,78125,125,5,1])
    (ts:=[(1000776,[5101,405635,991769,453272,503954,870497,670449,753285,70054,720146,289691,293873,552558,102886,885064,78125,125,5,1]),(305472,[305473,997894,925309,108899,258926,346815,452898,705443,293517,818638,70443,726917,12168,678149,758632,3125,25,5,1]),(589563,[461801,223594,595780,34497,810438,865942,870742,916205,769629,872303,389275,254022,109506,390625,625,25,5,1]),(140095,[450777,724814,994162,180256,856196,774354,697919,86652,794695,304200,388414,758632,3125,25,5,1]),(393591,[158461,232674,850016,569862,546241,425261,72997,12843,681308,852026,755962,15625,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime7,prime7,prime23,prime37,by simp⟩
  · decide +kernel
theorem prime1082381 : Nat.Prime 1082381 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,5,13,23,181]) (top:=[1082380,1072960,1077671,588892,144790,507876,826454,468275,120497,593710,362644,778532,308984,854607,158976,65536,256,16,4,2,1])
    (ts:=[(1082380,[1072960,1077671,588892,144790,507876,826454,468275,120497,593710,362644,778532,308984,854607,158976,65536,256,16,4,2,1]),(17447,[441454,607788,466838,759378,393741,891960,478456,792349,697216,70290,19297,460183,1242,8192,64,8,2,1]),(914258,[23073,274249,428845,1060840,1070773,901604,950123,1060388,865016,400944,866070,1048576,1024,32,4,2,1]),(1020254,[919896,825257,802586,557640,487176,416781,1053312,560813,344257,654715,947161,2048,32,4,2,1]),(293716,[695080,551997,220139,304346,156980,294647,227049,811941,2048,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime5,prime13,prime23,prime181,by simp⟩
  · decide +kernel
theorem prime1108561 : Nat.Prime 1108561 := by
  apply lucas_by_trace (a:=14) (fs:=[2,2,2,2,3,5,31,149]) (top:=[1108560,1107072,1106207,1106738,423075,386890,619587,965937,713597,614401,822387,837095,54453,833409,838271,82660,294365,38416,196,14,1])
    (ts:=[(1108560,[1107072,1106207,1106738,423075,386890,619587,965937,713597,614401,822387,837095,54453,833409,838271,82660,294365,38416,196,14,1]),(488690,[488691,443394,335563,978185,624876,775226,183260,968975,185772,185147,570228,1072988,998149,957920,705152,537824,196,14,1]),(937349,[151545,478273,933870,546051,301793,541066,589779,1068850,1091749,548975,1016132,1059301,835501,748228,878170,2744,14,1]),(612245,[102279,869480,38032,629015,305709,621941,776964,11841,389697,650184,48679,294365,38416,196,14,1]),(361787,[55806,699052,1018279,1038231,437526,658599,1050028,799729,498143,100209,2744,14,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime5,prime31,prime149,by simp⟩
  · decide +kernel
theorem prime859 : Nat.Prime 859 := by
  apply lucas_by_trace (a:=2) (fs:=[2,3,11,13]) (top:=[858,711,82,829,348,461,64,8,2,1])
    (ts:=[(858,[711,82,829,348,461,64,8,2,1]),(260,[261,684,363,504,256,16,4,2,1]),(793,[654,298,512,16,4,2,1]),(773,[735,252,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime11,prime13,by simp⟩
  · decide +kernel
theorem prime1178549 : Nat.Prime 1178549 := by
  apply lucas_by_trace (a:=10) (fs:=[2,2,7,7,7,859]) (top:=[1178548,1175116,623137,625651,899378,751242,361121,482110,213261,380842,1136964,187344,758538,431696,1116768,697521,1001884,10000,100,10,1])
    (ts:=[(1178548,[1175116,623137,625651,899378,751242,361121,482110,213261,380842,1136964,187344,758538,431696,1116768,697521,1001884,10000,100,10,1]),(65960,[557674,1173883,307876,429912,82366,8860,555026,757000,449710,74792,775384,895678,998541,11735,100000,100,10,1]),(406624,[1052818,820655,1019110,1077307,706937,557018,11735,100000,100,10,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime7,prime7,prime7,prime859,by simp⟩
  · decide +kernel
theorem prime1192837 : Nat.Prime 1192837 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,107,929]) (top:=[1192836,5569,2785,223196,621406,381026,600728,371905,536132,709991,1104881,857059,751561,1086392,137166,262144,512,16,4,2,1])
    (ts:=[(1192836,[5569,2785,223196,621406,381026,600728,371905,536132,709991,1104881,857059,751561,1086392,137166,262144,512,16,4,2,1]),(757907,[757908,666060,112781,106835,16092,19507,568397,838227,433747,559565,54120,772164,5709,77498,4096,64,8,2,1]),(222421,[578793,1053242,438183,236393,10257,1053552,1058465,857530,904315,1024,32,4,2,1]),(635800,[742295,455081,1030983,185331,1001819,1048576,1024,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime107,prime929,by simp⟩
  · decide +kernel
theorem prime1244797 : Nat.Prime 1244797 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,7,7,29,73]) (top:=[1244796,5689,2845,493262,68570,108304,893777,335246,83598,1075938,140824,474479,28743,37712,916702,262144,512,16,4,2,1])
    (ts:=[(1244796,[5689,2845,493262,68570,108304,893777,335246,83598,1075938,140824,474479,28743,37712,916702,262144,512,16,4,2,1]),(168027,[168028,98493,130416,656630,871849,770266,1234861,760066,1027250,666776,276031,250498,1007280,1189710,4096,64,8,2,1]),(541468,[735243,721507,1123694,605399,715523,1019862,987246,1220702,1102756,780016,56762,163469,852355,1024,32,4,2,1]),(1192616,[672966,764500,201777,63767,162744,868672,42816,323387,940693,974465,1048576,1024,32,4,2,1]),(853596,[353257,423839,436387,1118976,869566,969187,523843,272373,835292,65536,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime7,prime7,prime29,prime73,by simp⟩
  · decide +kernel
theorem prime1248209 : Nat.Prime 1248209 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,13,17,353]) (top:=[1248208,1244676,930620,168716,511941,352827,192761,641047,209139,681218,377880,315614,1019795,528962,582411,178888,19683,81,9,3,1])
    (ts:=[(1248208,[1244676,930620,168716,511941,352827,192761,641047,209139,681218,377880,315614,1019795,528962,582411,178888,19683,81,9,3,1]),(1219782,[997182,27453,122014,1122904,430298,710172,278757,934292,445427,496779,430822,759629,177147,243,9,3,1]),(3885,[501691,187157,711273,1044555,910782,1189741,535759,151489,1109888,166550,992400,574636,6561,81,9,3,1]),(485400,[676871,968951,781043,1171986,450935,785689,367708,346114,729,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime13,prime17,prime353,by simp⟩
  · decide +kernel
theorem prime1330237 : Nat.Prime 1330237 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,3,3,3,109,113]) (top:=[1330236,5881,666049,136573,605595,494857,440795,762402,1012170,1008347,865608,762484,683054,1322371,293034,822405,453966,3125,25,5,1])
    (ts:=[(1330236,[5881,666049,136573,605595,494857,440795,762402,1012170,1008347,865608,762484,683054,1322371,293034,822405,453966,3125,25,5,1]),(444429,[444430,228756,533334,1249408,113055,95123,599851,508879,599909,323030,363729,1263429,847536,1273762,875796,15625,125,5,1]),(266812,[19168,1179257,1159318,842153,455027,340565,100198,1232717,372376,939593,3125,25,5,1]),(1206660,[1081451,731545,670811,799517,1313447,889752,789789,528194,606570,939593,3125,25,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime3,prime109,prime113,by simp⟩
  · decide +kernel
theorem prime355063 : Nat.Prime 355063 := by
  apply lucas_by_trace (a:=7) (fs:=[2,3,17,59,59]) (top:=[355062,64499,284749,275250,320362,213094,50414,72513,147768,186781,148835,105089,296122,95454,200164,16807,49,7,1])
    (ts:=[(355062,[64499,284749,275250,320362,213094,50414,72513,147768,186781,148835,105089,296122,95454,200164,16807,49,7,1]),(135089,[135090,140609,87098,38902,243976,348122,318378,78018,263589,167515,196913,235448,193525,113417,343,7,1]),(154368,[165913,85313,152473,218535,124123,347083,303024,325662,286570,317976,200164,16807,49,7,1]),(244971,[126240,154158,274177,48441,174012,160177,152796,61427,335959,16807,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime17,prime59,prime59,by simp⟩
  · decide +kernel
theorem prime1420253 : Nat.Prime 1420253 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,355063]) (top:=[1420252,6949,1416778,1397657,1280977,482684,539040,643246,967412,1367988,517542,1257541,910024,960590,350224,676899,1024,32,4,2,1])
    (ts:=[(1420252,[6949,1416778,1397657,1280977,482684,539040,643246,967412,1367988,517542,1257541,910024,960590,350224,676899,1024,32,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime355063,by simp⟩
  · decide +kernel
theorem prime1460341 : Nat.Prime 1460341 := by
  apply lucas_by_trace (a:=14) (fs:=[2,2,3,3,5,7,19,61]) (top:=[1460340,1458632,1243894,315316,489952,166785,227986,364258,1206101,297947,108956,37858,263793,342125,711303,549700,147457,537824,196,14,1])
    (ts:=[(1460340,[1458632,1243894,315316,489952,166785,227986,364258,1206101,297947,108956,37858,263793,342125,711303,549700,147457,537824,196,14,1]),(477256,[477257,760226,684867,750327,645817,1262155,1309188,404051,60582,595304,169817,1096753,414919,912242,107551,268952,2744,14,1]),(402783,[1136619,1057164,297936,918864,1275810,1130562,1152129,1120617,452546,189981,403476,781576,1275982,131062,844646,38416,196,14,1]),(1307383,[545776,193956,1446722,976142,620515,950601,1162526,1181812,427007,422392,1384169,1372682,1304888,604057,227831,2744,14,1]),(657946,[1116404,348623,383017,313376,938785,172592,786895,1075331,451690,412656,374161,374527,142316,38416,196,14,1]),(1409646,[904983,1370082,61927,1412336,1431592,392397,978501,5000,682993,394095,147457,537824,196,14,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime5,prime7,prime19,prime61,by simp⟩
  · decide +kernel
theorem prime1469189 : Nat.Prime 1469189 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,7,137,383]) (top:=[1469188,1465356,1916,1292821,1075234,1378324,242983,752508,1148657,328696,220713,621753,446342,1156671,892485,1255926,2048,32,4,2,1])
    (ts:=[(1469188,[1465356,1916,1292821,1075234,1378324,242983,752508,1148657,328696,220713,621753,446342,1156671,892485,1255926,2048,32,4,2,1]),(82352,[284542,1353796,803628,132775,554632,704180,257828,693146,208690,1232534,648971,1110527,1232274,4096,64,8,2,1]),(573551,[846795,538246,1300497,288411,952626,1074023,316502,1397101,1048576,1024,32,4,2,1]),(1373606,[1332442,699713,287188,455418,291379,741435,616927,16384,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime7,prime137,prime383,by simp⟩
  · decide +kernel
theorem prime1515541 : Nat.Prime 1515541 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,13,29,67]) (top:=[1515540,1741,871,304364,925284,1134551,864888,1310230,734215,610079,933554,551024,406555,192511,746329,810903,2048,32,4,2,1])
    (ts:=[(1515540,[1741,871,304364,925284,1134551,864888,1310230,734215,610079,933554,551024,406555,192511,746329,810903,2048,32,4,2,1]),(902235,[902236,824882,104918,988242,282687,1308775,1382768,1335392,876884,18159,601101,823222,939096,738796,32768,128,8,2,1]),(688461,[626174,55267,108394,123323,305063,1075646,12537,966764,1363163,447464,771997,188316,602346,262144,512,16,4,2,1]),(739774,[276678,663391,114825,320987,1074155,211307,249509,303192,874621,1377223,408232,184699,16384,128,8,2,1]),(600068,[973990,668861,1421497,120996,716473,80715,1184444,159436,110934,1149413,212530,4096,64,8,2,1]),(1334921,[1133026,1442132,744875,1300273,1498575,418295,430000,1243409,1323238,1163222,2048,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime13,prime29,prime67,by simp⟩
  · decide +kernel
theorem prime1534289 : Nat.Prime 1534289 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,7,7,19,103]) (top:=[1534288,3917,529950,734079,1290388,702602,369240,125889,475610,1219134,1525461,798908,934867,839950,464267,740076,177147,243,9,3,1])
    (ts:=[(1534288,[3917,529950,734079,1290388,702602,369240,125889,475610,1219134,1525461,798908,934867,839950,464267,740076,177147,243,9,3,1]),(470848,[1176651,221502,1506838,1484511,1113704,523700,901473,1434213,180815,589590,382367,1186900,36295,60034,729,27,3,1]),(1313756,[516980,988157,849717,1407312,881589,22610,339766,1440320,1400124,612512,243650,804694,19683,81,9,3,1]),(1127189,[564912,52805,1306442,1426683,340998,1207434,442116,1504657,979965,180102,2187,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime7,prime7,prime19,prime103,by simp⟩
  · decide +kernel
theorem prime384253 : Nat.Prime 384253 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,11,41,71]) (top:=[384252,335942,360098,2438,135448,35524,92483,173802,180601,101495,236203,255172,59571,319295,2048,32,4,2,1])
    (ts:=[(384252,[335942,360098,2438,135448,35524,92483,173802,180601,101495,236203,255172,59571,319295,2048,32,4,2,1]),(190775,[190776,222820,38827,122351,23389,185384,189534,2008,83332,177386,34576,277884,32768,128,8,2,1]),(205187,[78543,264423,26056,154160,37564,250069,138104,167443,291599,301807,131072,256,16,4,2,1]),(45293,[289051,238369,369301,128272,264553,84794,109096,54469,262144,512,16,4,2,1]),(131770,[217531,202949,188061,318474,218103,177615,27739,175887,1024,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime11,prime41,prime71,by simp⟩
  · decide +kernel
theorem prime1537013 : Nat.Prime 1537013 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,384253]) (top:=[1537012,1529784,3614,643510,826900,8790,706540,668450,1384229,946287,881215,721808,525812,536676,771394,703543,2048,32,4,2,1])
    (ts:=[(1537012,[1529784,3614,643510,826900,8790,706540,668450,1384229,946287,881215,721808,525812,536676,771394,703543,2048,32,4,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime384253,by simp⟩
  · decide +kernel
theorem prime1708169 : Nat.Prime 1708169 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,2,7,11,47,59]) (top:=[1708168,1704036,16839,830787,745223,1236613,1474811,267252,987654,1007434,1504116,1037755,4188,347951,773375,807734,33842,46656,216,6,1])
    (ts:=[(1708168,[1704036,16839,830787,745223,1236613,1474811,267252,987654,1007434,1504116,1037755,4188,347951,773375,807734,33842,46656,216,6,1]),(333252,[335482,1290253,689313,581705,312431,1338558,80861,882458,1199774,1515358,1702489,456771,237306,203052,279936,216,6,1]),(443391,[276526,902255,980542,327238,639280,15704,34899,1262733,696466,1171756,97040,508205,97366,1536851,1296,36,6,1]),(418275,[184950,567127,205628,1434078,387031,1369071,1567467,783075,924392,1105447,1155007,1679616,1296,36,6,1]),(810010,[243249,1235351,1487718,733097,1309218,765451,1224586,1412344,1306966,39551,203052,279936,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime7,prime11,prime47,prime59,by simp⟩
  · decide +kernel
theorem prime1768537 : Nat.Prime 1768537 := by
  apply lucas_by_trace (a:=5) (fs:=[2,2,2,3,3,7,11,11,29]) (top:=[1768536,1761756,1733027,901823,1574649,64067,820213,1295129,1379735,218271,1656233,1629273,485512,789492,948916,568016,412595,15625,125,5,1])
    (ts:=[(1768536,[1761756,1733027,901823,1574649,64067,820213,1295129,1379735,218271,1656233,1629273,485512,789492,948916,568016,412595,15625,125,5,1]),(811882,[811883,1684698,402841,1282983,1161474,460739,113924,755898,1702599,765761,965420,362263,1102360,1221363,1434010,390625,625,25,5,1]),(1036301,[997376,685861,1040524,1755391,995646,698027,1190282,1153779,1088730,805611,323937,874133,1302600,1472190,78125,125,5,1]),(904415,[1376163,1670363,1763396,1656271,1216538,1396024,1601578,530812,1010280,1758187,1197248,1112428,479510,184588,625,25,5,1]),(545661,[1467449,97940,1252879,526926,478591,614317,1027299,1697784,492879,1166829,260520,294438,78125,125,5,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime3,prime7,prime11,prime11,prime29,by simp⟩
  · decide +kernel
theorem prime1806901 : Nat.Prime 1806901 := by
  apply lucas_by_trace (a:=10) (fs:=[2,2,3,5,5,19,317]) (top:=[1806900,1901,736990,518932,191123,542038,1488467,1725915,553746,89513,516028,1259358,663964,605249,302514,389572,940363,1000000,1000,10,1])
    (ts:=[(1806900,[1901,736990,518932,191123,542038,1488467,1725915,553746,89513,516028,1259358,663964,605249,302514,389572,940363,1000000,1000,10,1]),(1522852,[1522853,1520651,669040,1277521,1324618,96739,371608,735847,832085,1254098,472288,891616,152243,1176007,1558158,783747,10000,100,10,1]),(163376,[343992,111206,1660047,1693493,993072,990088,264152,872737,863403,1060355,841255,886839,1163404,672677,677957,100000,100,10,1]),(1186294,[1166737,1561000,174230,246680,125761,1637174,114721,1655565,135189,119892,698736,1306067,677957,100000,100,10,1]),(1802668,[1404093,279637,1116937,654932,1008054,1640786,1163404,672677,677957,100000,100,10,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime5,prime19,prime317,by simp⟩
  · decide +kernel
theorem prime491 : Nat.Prime 491 := by
  apply lucas_by_trace (a:=2) (fs:=[2,5,7,7]) (top:=[490,444,217,438,362,128,8,2,1])
    (ts:=[(490,[444,217,438,362,128,8,2,1]),(381,[390,237,168,64,8,2,1]),(138,[268,466,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime5,prime7,prime7,by simp⟩
  · decide +kernel
theorem prime1814737 : Nat.Prime 1814737 := by
  apply lucas_by_trace (a:=13) (fs:=[2,2,2,2,3,7,11,491]) (top:=[1814736,1807868,203901,618709,1325409,1018275,469634,1688049,456982,594475,771559,1700856,1530282,1214956,1661108,1153776,25276,1197335,2197,13,1])
    (ts:=[(1814736,[1807868,203901,618709,1325409,1018275,469634,1688049,456982,594475,771559,1700856,1530282,1214956,1661108,1153776,25276,1197335,2197,13,1]),(673524,[673525,671743,1413373,979235,1256369,548417,1657998,1427281,69840,1095185,1092821,370233,642557,879825,796841,991082,28561,169,13,1]),(1648293,[787360,1606314,162052,1663091,264048,622738,1370180,1442583,916706,1298792,1186274,645088,1001890,642170,1047459,2197,13,1]),(337740,[170336,689858,51533,596889,984831,1103645,895787,229179,448181,1411472,639366,18586,375591,180907,371293,169,13,1]),(1606107,[1090439,1708207,470510,596424,964122,1257754,481192,328588,1047459,2197,13,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime7,prime11,prime491,by simp⟩
  · decide +kernel
theorem prime1319 : Nat.Prime 1319 := by
  apply lucas_by_trace (a:=13) (fs:=[2,659]) (top:=[1318,1194,793,484,1297,338,360,654,169,13,1])
    (ts:=[(1318,[1194,793,484,1297,338,360,654,169,13,1]),(169,[13,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime659,by simp⟩
  · decide +kernel
theorem prime459013 : Nat.Prime 459013 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,29,1319]) (top:=[459012,205976,126518,428418,289519,192828,120688,404892,235630,29121,255591,186857,119103,371864,16384,128,8,2,1])
    (ts:=[(459012,[205976,126518,428418,289519,192828,120688,404892,235630,29121,255591,186857,119103,371864,16384,128,8,2,1]),(306234,[306235,253063,282352,217170,57530,329457,194296,39279,34722,419057,72572,362986,262144,512,16,4,2,1]),(221552,[273045,26306,151519,348444,438039,230250,325307,139192,110417,32768,128,8,2,1]),(312247,[350863,87989,280454,261100,1024,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime29,prime1319,by simp⟩
  · decide +kernel
theorem prime1836053 : Nat.Prime 1836053 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,459013]) (top:=[1836052,1828152,1832103,160573,352575,1803051,513917,1655357,530742,1511477,510060,1344886,1815426,944794,266956,371718,16384,128,8,2,1])
    (ts:=[(1836052,[1828152,1832103,160573,352575,1803051,513917,1655357,530742,1511477,510060,1344886,1815426,944794,266956,371718,16384,128,8,2,1]),(16,[4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime459013,by simp⟩
  · decide +kernel
theorem prime487 : Nat.Prime 487 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,3,3,3,3]) (top:=[486,155,431,312,426,239,27,3,1])
    (ts:=[(486,[155,431,312,426,239,27,3,1]),(232,[233,78,274,122,243,9,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime3,prime3,prime3,prime3,by simp⟩
  · decide +kernel
theorem prime1899301 : Nat.Prime 1899301 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,5,13,487]) (top:=[1899300,1949,1898326,1449485,1729169,182114,1348366,20241,1359786,1322477,696652,937214,860864,420183,618063,634015,16384,128,8,2,1])
    (ts:=[(1899300,[1949,1898326,1449485,1729169,182114,1348366,20241,1359786,1322477,696652,937214,860864,420183,618063,634015,16384,128,8,2,1]),(1875791,[1875792,237766,1793147,588969,167389,276700,728521,15121,1030066,1016171,458586,1759216,843165,1569719,524288,512,16,4,2,1]),(1578975,[1658137,746893,1251434,514120,1359185,96517,191263,1429607,515198,1524289,573900,1598374,1095553,791404,2048,32,4,2,1]),(1517003,[359269,743220,869345,1292200,1768963,1527430,313222,965742,700187,334291,1170561,1383278,131072,256,16,4,2,1]),(708002,[787288,1104456,1663173,996288,301498,1145902,636759,32768,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime5,prime13,prime487,by simp⟩
  · decide +kernel
theorem prime1954717 : Nat.Prime 1954717 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,29,41,137]) (top:=[1954716,1947588,3564,1198796,736187,63416,1840687,784499,1614241,1824258,519366,498323,380527,1412983,383396,1278454,16384,128,8,2,1])
    (ts:=[(1954716,[1947588,3564,1198796,736187,63416,1840687,784499,1614241,1824258,519366,498323,380527,1412983,383396,1278454,16384,128,8,2,1]),(420571,[420572,1669498,1883476,930107,1046335,212953,106872,620724,1553963,457680,1163068,493604,1017574,1431223,524288,512,16,4,2,1]),(1243834,[188593,62901,1157887,1162227,1318162,1907684,825628,1479021,1616048,1080740,454047,65536,256,16,4,2,1]),(173083,[812107,295056,1646041,362019,452655,1685267,662957,1202418,151123,1407863,569740,2048,32,4,2,1]),(1144796,[875903,312835,269312,1801357,729655,1874698,1692990,1490000,1296972,8192,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime29,prime41,prime137,by simp⟩
  · decide +kernel
theorem prime2334961 : Nat.Prime 2334961 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,2,3,3,3,5,23,47]) (top:=[2334960,2332800,1402758,462824,1545427,638323,359831,1741141,352964,1329544,941365,1227478,1042359,1664780,498507,917254,374634,1094879,2401,49,7,1])
    (ts:=[(2334960,[2332800,1402758,462824,1545427,638323,359831,1741141,352964,1329544,941365,1227478,1042359,1664780,498507,917254,374634,1094879,2401,49,7,1]),(1112454,[1112455,1338225,499494,1032211,1699949,1224286,1727443,2305698,2293058,1284885,884803,1054884,727812,412794,591630,1949737,16807,49,7,1]),(1772688,[1050118,2201937,819485,346702,1229043,2918,43301,547128,1964943,2205636,1132064,185018,2291122,1261472,960945,823543,343,7,1]),(1201799,[295775,755252,2216911,1214085,1754018,135849,599295,1889775,560074,925784,1547218,1806449,1973354,117649,343,7,1]),(297415,[564071,1515326,1224346,1689868,1246054,1342420,254547,1678760,638373,554597,1806449,1973354,117649,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime3,prime3,prime5,prime23,prime47,by simp⟩
  · decide +kernel
theorem prime2511637 : Nat.Prime 2511637 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,311,673]) (top:=[2511636,2503556,4040,2237011,2444831,1812653,2119961,1947479,188712,2153788,2380932,1472505,2280853,892515,114860,1842027,524288,512,16,4,2,1])
    (ts:=[(2511636,[2503556,4040,2237011,2444831,1812653,2119961,1947479,188712,2153788,2380932,1472505,2280853,892515,114860,1842027,524288,512,16,4,2,1]),(1623559,[1623560,1700228,2101521,1379730,769292,1922145,1356814,1782568,861203,1500260,822339,1792630,584972,2481725,903151,4096,64,8,2,1]),(595157,[1637066,238306,1729305,729858,915583,113548,550661,34013,32768,128,8,2,1]),(1432400,[295361,630111,1395497,1311913,2286093,1194538,1892231,16384,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime311,prime673,by simp⟩
  · decide +kernel
theorem prime2574181 : Nat.Prime 2574181 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,3,3,5,7,227]) (top:=[2574180,2269,2573046,2351264,1417456,1728204,1990553,326546,1549738,1181289,1043181,1233046,1850474,1916463,397026,848623,524288,512,16,4,2,1])
    (ts:=[(2574180,[2269,2573046,2351264,1417456,1728204,1990553,326546,1549738,1181289,1043181,1233046,1850474,1916463,397026,848623,524288,512,16,4,2,1]),(2014880,[2014881,2556917,1576507,2464166,1404556,794969,2364365,1312621,1530292,531051,543530,1580641,1216842,1630916,180158,8192,64,8,2,1]),(2266852,[1909674,98535,2371340,1745822,1173068,2073062,2155445,1067964,1941341,1146512,1885121,1170539,1988696,616694,32768,128,8,2,1]),(1261411,[247360,2024996,1769619,1361590,966677,2151840,2495754,812896,992594,787633,739817,2242233,1414126,1620123,2048,32,4,2,1]),(722332,[648889,209881,1040892,56274,265943,2115590,2408207,1414126,1620123,2048,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime3,prime3,prime5,prime7,prime227,by simp⟩
  · decide +kernel
theorem prime2601481 : Nat.Prime 2601481 := by
  apply lucas_by_trace (a:=17) (fs:=[2,2,2,3,5,7,19,163]) (top:=[2601480,2599200,153235,250792,1653995,261225,2448466,205391,2371914,307853,2317370,1998244,821899,1257604,981536,1940695,2120008,1966593,83521,289,17,1])
    (ts:=[(2601480,[2599200,153235,250792,1653995,261225,2448466,205391,2371914,307853,2317370,1998244,821899,1257604,981536,1940695,2120008,1966593,83521,289,17,1]),(598837,[598838,169672,1418387,831163,2515052,147164,879844,938,1618529,753892,2096683,1789908,1623723,2116839,826797,2108056,724240,4913,17,1]),(534923,[1051456,238364,1010424,1153644,1181858,644191,2133273,1594131,613868,984353,1599428,265879,643071,2199374,481630,1906156,4913,17,1]),(2014510,[2324949,1088031,1100976,449134,1042389,57412,770487,427685,1331116,1203782,1010279,290529,792120,1870861,1222519,1419857,289,17,1]),(1047677,[2017072,1631285,842731,2467346,2522431,1531055,1191254,2385377,522665,1184821,1209889,857722,383267,1186880,83521,289,17,1]),(2019937,[939960,338728,399537,1158082,1391279,1317172,75774,190856,2199374,481630,1906156,4913,17,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime7,prime19,prime163,by simp⟩
  · decide +kernel
theorem prime1171 : Nat.Prime 1171 := by
  apply lucas_by_trace (a:=2) (fs:=[2,3,3,5,13]) (top:=[1170,139,693,964,1009,1011,512,16,4,2,1])
    (ts:=[(1170,[139,693,964,1009,1011,512,16,4,2,1]),(420,[421,170,405,299,583,64,8,2,1]),(70,[103,186,200,1161,128,8,2,1]),(166,[197,953,877,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime3,prime5,prime13,by simp⟩
  · decide +kernel
theorem prime2740141 : Nat.Prime 2740141 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,3,5,13,1171]) (top:=[2740140,2341,650604,2076869,1665394,2050210,2372631,1560951,219983,2111908,67676,2209749,2665728,1298140,987696,1216068,1424905,183074,7776,36,6,1])
    (ts:=[(2740140,[2341,650604,2076869,1665394,2050210,2372631,1560951,219983,2111908,67676,2209749,2665728,1298140,987696,1216068,1424905,183074,7776,36,6,1]),(1075812,[1075813,2453828,1596701,1141857,1341946,1134049,467620,1561694,1412046,343988,405178,1709304,921832,571181,2620851,1182010,46656,216,6,1]),(529301,[1774950,1905919,1866214,1813879,2394806,1380148,225135,1966320,315196,691101,315955,1966562,257594,2372272,481047,1679616,1296,36,6,1]),(2234860,[2600996,865450,2604097,2426766,444137,168350,1687744,1590944,107683,195574,611598,2197205,1671217,1110382,46656,216,6,1]),(2466526,[2403558,969287,1456394,1457628,283428,4385,876846,1857273,1296,36,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime5,prime13,prime1171,by simp⟩
  · decide +kernel
theorem prime2834581 : Nat.Prime 2834581 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,5,7,17,397]) (top:=[2834580,2381,769570,2175783,2400469,2525542,257186,1135854,1773382,1655711,1177998,2497073,2547555,2326878,665938,521725,2414701,939975,7776,36,6,1])
    (ts:=[(2834580,[2381,769570,2175783,2400469,2525542,257186,1135854,1773382,1655711,1177998,2497073,2547555,2326878,665938,521725,2414701,939975,7776,36,6,1]),(1287250,[1287251,2074392,813273,177768,1598366,2102828,2301873,1985427,113675,903382,2651861,1489717,286139,2296759,2042647,2172351,279936,216,6,1]),(2220473,[2292853,997177,101268,6742,1000278,155936,329117,2128597,2764660,1736978,1212947,2378045,697395,290631,1521951,1679616,1296,36,6,1]),(495215,[2514865,1194612,1475742,1138173,50604,2274198,713681,1475624,165670,933545,2750666,2204403,1054553,12512,2658709,46656,216,6,1]),(1545508,[739408,2593357,1246345,1601204,1475223,2734430,2121437,2146038,883117,2336864,66430,1879013,2764601,939975,7776,36,6,1]),(1387739,[1143482,743809,1144216,807732,1136355,2627020,1402351,2702592,1779349,46656,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime7,prime17,prime397,by simp⟩
  · decide +kernel
theorem prime2853661 : Nat.Prime 2853661 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,199,239]) (top:=[2853660,2851272,2852467,2645523,2474216,711226,2666134,34119,402582,2027996,44074,2030445,2112771,773237,515214,2599740,2097152,1024,32,4,2,1])
    (ts:=[(2853660,[2851272,2852467,2645523,2474216,711226,2666134,34119,402582,2027996,44074,2030445,2112771,773237,515214,2599740,2097152,1024,32,4,2,1]),(2535542,[2535543,1941196,2239564,2637059,1560766,808212,1936017,2757835,646007,851925,1441219,2638714,1229292,792148,382644,16384,128,8,2,1]),(1185060,[2840103,2041791,1446826,1519333,2220843,2388361,2658296,2145241,1646275,908019,641547,2242716,1439656,829964,131072,256,16,4,2,1]),(1467847,[1738642,1353510,1881590,1621559,1534187,2128259,790246,198037,191322,16384,128,8,2,1]),(1785110,[505844,1525728,2118345,305436,1238407,2468703,1583425,822293,2681286,2048,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime199,prime239,by simp⟩
  · decide +kernel
theorem prime3116077 : Nat.Prime 3116077 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,19,79,173]) (top:=[3116076,3107076,3111577,1127887,741816,1717550,1484113,916717,1342126,2380053,1441277,733909,2035524,1404880,1420014,1525562,2156454,2048,32,4,2,1])
    (ts:=[(3116076,[3107076,3111577,1127887,741816,1717550,1484113,916717,1342126,2380053,1441277,733909,2035524,1404880,1420014,1525562,2156454,2048,32,4,2,1]),(2839812,[2839813,3084258,2966536,88719,630431,1483566,3092510,670148,2977406,972031,1154811,2616312,688264,3016764,506595,32768,128,8,2,1]),(1538911,[786572,1660567,2037957,1786519,2427618,1252919,1486712,2992709,1475747,17782,1816170,742249,1048576,1024,32,4,2,1]),(2573363,[1712061,614384,1907696,1955480,2163775,2693975,1936497,2434713,2564079,2522620,524288,512,16,4,2,1]),(2673543,[1616080,2468995,852414,2685629,1775064,740269,2550790,2868321,1873366,131072,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime19,prime79,prime173,by simp⟩
  · decide +kernel
theorem prime3248701 : Nat.Prime 3248701 := by
  apply lucas_by_trace (a:=10) (fs:=[2,2,3,5,5,7,7,13,17]) (top:=[3248700,2549,2014074,2794905,2105345,2291884,2228372,1105756,2241139,1839295,1967202,887950,1409702,2895987,2659714,635999,1643027,1101685,1000000,1000,10,1])
    (ts:=[(3248700,[2549,2014074,2794905,2105345,2291884,2228372,1105756,2241139,1839295,1967202,887950,1409702,2895987,2659714,635999,1643027,1101685,1000000,1000,10,1]),(275203,[275204,226969,219548,2933814,1277387,2313780,1370690,1741267,450494,2530354,1484,291217,1324833,1951749,587987,504909,2538970,10000,100,10,1]),(1731717,[2517481,1605704,196700,92364,1125660,1769639,2580723,1832941,3218296,674620,2328358,3215016,641166,1357309,1360345,2648793,10000,100,10,1]),(1098586,[118718,2887538,2016936,417136,2116180,2597066,2994730,2646748,1624809,733624,1178622,1409465,1554898,1589043,2961367,253897,1000,10,1]),(1447019,[2047587,1272529,946167,162950,362792,2234164,484101,1348832,2564036,114006,3074854,472738,2966652,375361,253897,1000,10,1]),(2636522,[1028451,1853169,1927137,2103100,806369,995831,2856027,2346962,305682,1932922,1793565,978495,1138913,1734519,100000,100,10,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime5,prime7,prime7,prime13,prime17,by simp⟩
  · decide +kernel
theorem prime3403441 : Nat.Prime 3403441 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,2,3,3,5,29,163]) (top:=[3403440,3400832,3020842,465485,2152648,1096552,3215726,3242849,2104776,535053,943438,680006,1123262,473945,233629,2338749,1063407,2896095,117649,343,7,1])
    (ts:=[(3403440,[3400832,3020842,465485,2152648,1096552,3215726,3242849,2104776,535053,943438,680006,1123262,473945,233629,2338749,1063407,2896095,117649,343,7,1]),(3237374,[3237375,2371645,1407077,1117620,450493,2019298,2989474,1852886,3392057,576957,2738782,2200848,3177784,3202210,1889903,2058924,2361360,2401,49,7,1]),(211915,[1536555,2532710,1187870,1327474,471642,2628242,1078018,1144539,776118,1397930,3127630,138005,1404791,2396383,1698645,3393087,16807,49,7,1]),(1832353,[1348397,3147763,3303855,3021978,2976376,1463722,3076039,1618638,3040019,2559754,293456,580414,2367574,823543,343,7,1]),(2644590,[969151,510359,48850,1078611,2172367,1891245,1181188,723249,1800958,1698645,3393087,16807,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime3,prime5,prime29,prime163,by simp⟩
  · decide +kernel
theorem prime3723721 : Nat.Prime 3723721 := by
  apply lucas_by_trace (a:=43) (fs:=[2,2,2,3,5,7,11,13,31]) (top:=[3723720,2729,358918,3214561,1500167,3706204,567441,1974530,1194783,3485982,2216059,1182307,985872,2428805,2838805,2220065,2975727,74307,1872991,79507,43,1])
    (ts:=[(3723720,[2729,358918,3214561,1500167,3706204,567441,1974530,1194783,3485982,2216059,1182307,985872,2428805,2838805,2220065,2975727,74307,1872991,79507,43,1]),(1246957,[1246958,535341,3092560,2727264,931338,1427090,2242361,2236931,3397662,1476109,2295564,2508158,2048491,1073578,284187,1151845,99829,3418801,1849,43,1]),(3637271,[3065418,2547766,3597851,3680973,2897343,2090541,115855,2057487,3368153,200845,1536513,3320008,1990257,671244,787320,2121492,1783324,1849,43,1]),(1896709,[2385849,3266450,3105520,2262432,44684,2461990,1850322,2564923,385525,739884,2478747,3605242,1609142,419230,3339687,2340472,3418801,1849,43,1]),(997624,[3600821,1987694,1916399,2588625,2808176,660454,184277,2623944,2294254,1598369,2677420,39240,411351,3516714,568926,1783324,1849,43,1]),(143508,[2298425,2008414,326150,461174,1716346,3722973,244673,3112707,3490317,3326129,1013988,2986336,622302,2105143,2340472,3418801,1849,43,1]),(3489058,[1916753,568666,2041958,86350,1994169,259787,3520616,3486369,1461453,315618,1359643,1349747,74307,1872991,79507,43,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime7,prime11,prime13,prime31,by simp⟩
  · decide +kernel
theorem prime3889261 : Nat.Prime 3889261 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,5,17,31,41]) (top:=[3889260,3886472,1394,3610647,3128733,1307403,1991129,285212,666545,3711123,2261002,1183370,3291620,252438,2931417,343991,152894,16384,128,8,2,1])
    (ts:=[(3889260,[3886472,1394,3610647,3128733,1307403,1991129,285212,666545,3711123,2261002,1183370,3291620,252438,2931417,343991,152894,16384,128,8,2,1]),(1968357,[1968358,2000402,3848117,2331635,839129,99911,2556256,2253945,1254076,813414,501486,272995,2616051,2863154,993016,524288,512,16,4,2,1]),(3441790,[1921452,1749742,1271139,151490,274054,1740878,3589588,3750413,1726061,2900560,2523634,376589,3076430,1410131,610086,2048,32,4,2,1]),(441060,[2359139,2032359,3681909,2418191,124269,3372221,2174373,1880150,1285203,3847972,3031002,3181524,1982854,8192,64,8,2,1]),(1599429,[1838563,3764261,3192011,1474020,3429646,2478679,3114979,1746955,2395952,231540,1375964,305788,32768,128,8,2,1]),(3467135,[420214,104766,2072625,702844,2219127,3484243,510619,2967452,3669719,2713738,2649696,610086,2048,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime5,prime17,prime31,prime41,by simp⟩
  · decide +kernel
theorem prime3990449 : Nat.Prime 3990449 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,7,11,41,79]) (top:=[3990448,6317,2337436,2569755,1644216,1390993,333902,2429221,795339,797765,698282,1089616,1532647,1027744,741731,2551063,1309180,2377560,2187,27,3,1])
    (ts:=[(3990448,[6317,2337436,2569755,1644216,1390993,333902,2429221,795339,797765,698282,1089616,1532647,1027744,741731,2551063,1309180,2377560,2187,27,3,1]),(2803720,[1025383,3682258,2293967,1041860,3516414,1979103,2117934,1170740,2571183,3953875,3279889,1101553,753262,2291906,1445795,6561,81,9,3,1]),(3615704,[2615730,3101210,711348,1607933,3777839,3050353,401454,552866,803250,2455640,3047404,1591115,2670008,168673,177147,243,9,3,1]),(3133020,[1293153,676339,1845132,2155715,1090869,904962,1641233,2678348,3040685,96977,262134,506019,177147,243,9,3,1]),(1194368,[4142,1128864,1779108,1330075,73599,61181,829941,1890061,2618379,2359206,1518057,531441,729,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime7,prime11,prime41,prime79,by simp⟩
  · decide +kernel
theorem prime4503001 : Nat.Prime 4503001 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,5,5,5,19,79]) (top:=[4503000,4500000,3390682,2836709,3331699,3972992,1387143,2213211,2055660,1366224,534780,2939222,2268896,2187687,1892823,4314375,3332561,2174990,1261800,2401,49,7,1])
    (ts:=[(4503000,[4500000,3390682,2836709,3331699,3972992,1387143,2213211,2055660,1366224,534780,2939222,2268896,2187687,1892823,4314375,3332561,2174990,1261800,2401,49,7,1]),(1513514,[1513515,3030506,1763596,2690081,3985315,43223,197767,4380491,3623041,1178863,193931,4485887,3591954,188328,2001621,4197813,509304,16807,49,7,1]),(2914027,[82039,351271,3153388,3650009,2020246,3881241,529322,4133735,871977,2772498,397019,2484955,3736292,1729437,4126424,2440891,117649,343,7,1]),(4006409,[3837185,1366658,2766251,3400043,1777770,659696,1883388,1047019,208350,996845,1568891,3303760,1866962,3577234,823543,343,7,1]),(730811,[1209878,224045,2389926,1009956,1048952,2273814,3761959,1272376,2958268,3100057,4126424,2440891,117649,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime5,prime5,prime19,prime79,by simp⟩
  · decide +kernel
theorem prime4648201 : Nat.Prime 4648201 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,5,5,61,127]) (top:=[4648200,4645152,3178390,2907740,4017623,3502274,3779670,806594,27431,183764,1116261,3014868,2110944,4065779,1306379,762757,742878,4461978,1116600,2401,49,7,1])
    (ts:=[(4648200,[4645152,3178390,2907740,4017623,3502274,3779670,806594,27431,183764,1116261,3014868,2110944,4065779,1306379,762757,742878,4461978,1116600,2401,49,7,1]),(1138798,[1138799,4637156,1956628,3245533,4476042,2956778,3050690,1450811,833639,1537933,1617896,2655002,641333,4310181,355865,2669787,1841318,16807,49,7,1]),(3738905,[363949,1870366,609813,2429188,4100413,3040468,87692,3313524,243714,2211094,2336411,809715,1086970,645394,2025856,4064939,823543,343,7,1]),(2455429,[603808,2114490,246898,577637,4515506,3593784,2794838,146881,621940,4636564,3863615,3344640,3167999,2401,49,7,1]),(1043733,[4059988,1074317,3875160,369428,3283538,1837454,3998729,4496452,691098,742878,4461978,1116600,2401,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime5,prime61,prime127,by simp⟩
  · decide +kernel
theorem prime4832941 : Nat.Prime 4832941 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,5,7,37,311]) (top:=[4832940,3109,3759341,3819175,3025799,1529322,2587318,309626,218019,1935224,2847008,2882437,2006594,4633483,2514125,4131070,3679436,2870906,411814,1296,36,6,1])
    (ts:=[(4832940,[3109,3759341,3819175,3025799,1529322,2587318,309626,218019,1935224,2847008,2882437,2006594,4633483,2514125,4131070,3679436,2870906,411814,1296,36,6,1]),(999346,[999347,614349,3963803,2153994,1739423,1043465,321599,512024,2134224,2156616,1658616,1385075,3228793,1237149,2308850,30521,1958886,46656,216,6,1]),(2771506,[1321167,3224842,3521985,49968,881762,4492199,3001422,3491718,1494081,2513743,3834151,1917274,2881272,3273324,517187,2858722,279936,216,6,1]),(893909,[4402105,1894829,4323244,4255667,4584014,172456,3043505,2174482,3495154,1707980,3393972,4032103,1518623,1701696,1499248,2470884,7776,36,6,1]),(1527045,[4634411,677498,4007946,2050886,4424313,2100636,3913640,949355,37191,4320873,3100118,4119909,2653509,279936,216,6,1]),(4668359,[707907,1409715,1806382,4761794,4765833,1417591,3098060,1849080,3103122,2653509,279936,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime7,prime37,prime311,by simp⟩
  · decide +kernel
theorem prime5377289 : Nat.Prime 5377289 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,7,131,733]) (top:=[5377288,7333,5056878,702191,670487,5326425,2165291,851457,1338358,4414292,2936747,4741070,1178372,1571175,2294244,3754038,2237412,2301129,59049,243,9,3,1])
    (ts:=[(5377288,[7333,5056878,702191,670487,5326425,2165291,851457,1338358,4414292,2936747,4741070,1178372,1571175,2294244,3754038,2237412,2301129,59049,243,9,3,1]),(2438012,[5273030,4374570,2621314,3107151,5202167,1894537,2347604,2121689,5046089,3941451,2912439,4346625,1861667,584927,2980304,177147,243,9,3,1]),(4427867,[1479802,5074957,15372,1773798,1952372,328338,1032915,28324,2209545,745804,2301129,59049,243,9,3,1]),(2589360,[231907,3626120,4707787,4667094,5121622,1019505,3081528,3657146,4782969,2187,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime7,prime131,prime733,by simp⟩
  · decide +kernel
theorem prime5501189 : Nat.Prime 5501189 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,7,11,53,337]) (top:=[5501188,7417,3709,2336408,4243100,3945694,3891950,2013515,5046740,2944690,1191334,2814029,1480283,1897311,3397967,1946337,5470637,1048576,1024,32,4,2,1])
    (ts:=[(5501188,[7417,3709,2336408,4243100,3945694,3891950,2013515,5046740,2944690,1191334,2814029,1480283,1897311,3397967,1946337,5470637,1048576,1024,32,4,2,1]),(2333766,[3170633,1342554,5267158,1559140,651372,2304233,1402652,4029887,1732437,436428,3518923,798480,973491,3545861,2887419,2048,32,4,2,1]),(3445129,[1750413,5033369,41625,4971704,3421807,3689567,3280144,4295895,5156926,1459742,5485064,3591861,2830784,1009969,32768,128,8,2,1]),(273580,[4593159,3975862,4439699,626312,1038743,3636775,4535520,1283475,1433907,1790345,860943,547298,4096,64,8,2,1]),(4726317,[1451287,4714423,2601106,2699653,3901317,5484323,4915772,320758,2019938,32768,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime7,prime11,prime53,prime337,by simp⟩
  · decide +kernel
theorem prime5541121 : Nat.Prime 5541121 := by
  apply lucas_by_trace (a:=14) (fs:=[2,2,2,2,2,2,2,2,3,3,5,13,37]) (top:=[5541120,5537792,3898520,1228344,1149217,1644518,3456781,4268233,5199013,85262,3693774,966222,5293539,54800,124560,277703,5054967,2562849,2597655,537824,196,14,1])
    (ts:=[(5541120,[5537792,3898520,1228344,1149217,1644518,3456781,4268233,5199013,85262,3693774,966222,5293539,54800,124560,277703,5054967,2562849,2597655,537824,196,14,1]),(1078259,[1078260,4418924,2387993,5509854,458430,4956855,2465742,649174,1966886,2335411,1280711,2577806,3493102,4622434,1072041,4067379,1466391,132205,2744,14,1]),(600827,[2520937,1948002,2944349,5319642,2348491,905370,5437142,1011608,4849943,2496366,5523751,4134176,1811326,2665052,4753795,4815465,1850870,38416,196,14,1]),(247271,[5422835,2380753,1504626,2322105,4733403,3896949,5137119,3547667,1657641,2846091,5459628,1849855,5435998,2310705,2083714,1988415,2744,14,1]),(4574018,[1814485,1247410,5531936,4063613,2514747,4441015,3130247,4796743,4628706,3989509,468714,614646,1840570,3747696,38416,196,14,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime3,prime3,prime5,prime13,prime37,by simp⟩
  · decide +kernel
theorem prime3907 : Nat.Prime 3907 := by
  apply lucas_by_trace (a:=2) (fs:=[2,3,3,7,31]) (top:=[3906,2699,1912,1841,1415,1124,549,1512,128,8,2,1])
    (ts:=[(3906,[2699,1912,1841,1415,1124,549,1512,128,8,2,1]),(3844,[3845,2036,2119,2083,3475,1500,1024,32,4,2,1]),(739,[542,1590,2533,970,2141,256,16,4,2,1]),(3105,[589,1098,1512,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime3,prime7,prime31,by simp⟩
  · decide +kernel
theorem prime6110549 : Nat.Prime 6110549 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,17,23,3907]) (top:=[6110548,7817,6106640,1233098,265365,156419,3530454,5824415,4924764,1362245,1848367,2420267,2485148,2743755,2377794,544971,4084408,2278059,2048,32,4,2,1])
    (ts:=[(6110548,[7817,6106640,1233098,265365,156419,3530454,5824415,4924764,1362245,1848367,2420267,2485148,2743755,2377794,544971,4084408,2278059,2048,32,4,2,1]),(5284980,[5246702,1475834,3484814,1582850,5083349,5666114,1333031,2805467,96579,3497887,591927,3159267,510551,2097152,1024,32,4,2,1]),(5965841,[4770174,2280200,4366182,2439036,2180980,4327203,3422691,5556717,435295,3224424,4040215,433874,5361898,65536,256,16,4,2,1]),(416916,[3443468,2928605,1431277,2608987,4116534,4556118,4096,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime17,prime23,prime3907,by simp⟩
  · decide +kernel
theorem prime6226921 : Nat.Prime 6226921 := by
  apply lucas_by_trace (a:=31) (fs:=[2,2,2,3,3,5,7,7,353]) (top:=[6226920,6223392,1863155,5849444,3861447,153711,1132732,6073519,4235332,324377,3220072,4237071,3401241,5743335,631735,158493,5971344,3598016,4435112,3721467,961,31,1])
    (ts:=[(6226920,[6223392,1863155,5849444,3861447,153711,1132732,6073519,4235332,324377,3220072,4237071,3401241,5743335,631735,158493,5971344,3598016,4435112,3721467,961,31,1]),(3800645,[3800646,5915292,3110727,3041272,2045952,3426159,4518783,3258256,1009333,1956525,2107443,954683,5431395,4773066,1282632,4759533,6108577,2077133,29791,31,1]),(3786821,[1436662,5801137,4422073,3837306,1459197,1872041,1127028,3123238,2730985,597410,1370759,3637796,3119984,747084,5706318,1748168,3510093,923521,961,31,1]),(4670725,[1869299,4334524,4164039,551823,4602808,4172628,5469960,5484332,3110807,4927490,2238464,4389736,5221,2502193,2615711,2928668,3280899,29791,31,1]),(3792451,[1982170,2679289,3709139,1497110,4666013,3448499,4300266,1460910,4256433,4582915,2121913,923521,961,31,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime3,prime5,prime7,prime7,prime353,by simp⟩
  · decide +kernel
theorem prime6293249 : Nat.Prime 6293249 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,2,2,2,2,2,13,31,61]) (top:=[6293248,7933,3225527,942187,2830921,1046950,5461792,1986308,1489476,3480832,25276,2959126,4882989,4559937,2541643,6181695,4384407,1107859,531441,729,27,3,1])
    (ts:=[(6293248,[7933,3225527,942187,2830921,1046950,5461792,1986308,1489476,3480832,25276,2959126,4882989,4559937,2541643,6181695,4384407,1107859,531441,729,27,3,1]),(5226322,[1539572,3218832,722158,4431600,4009839,2513514,4381527,4935705,5574617,385261,890502,2877108,3221494,4893279,4782969,2187,27,3,1]),(4942055,[2448872,4040377,5942689,1379067,3794899,3841484,2244224,3463196,2380036,2642541,3281291,566723,1107859,531441,729,27,3,1]),(3174566,[169319,4681719,1303896,1911376,3951918,760388,1800419,621809,2122868,3550624,1700169,3323577,531441,729,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime13,prime31,prime61,by simp⟩
  · decide +kernel
theorem prime823 : Nat.Prime 823 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,137]) (top:=[822,665,200,371,534,606,729,27,3,1])
    (ts:=[(822,[665,200,371,534,606,729,27,3,1]),(648,[649,332,189,764,800,81,9,3,1]),(729,[27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime137,by simp⟩
  · decide +kernel
theorem prime6778229 : Nat.Prime 6778229 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,29,71,823]) (top:=[6778228,6769996,6774113,4765492,4278559,1763936,6740669,1599367,2903885,5260772,4589783,4432116,3601805,3299114,2294706,4284824,5972230,6441516,4096,64,8,2,1])
    (ts:=[(6778228,[6769996,6774113,4765492,4278559,1763936,6740669,1599367,2903885,5260772,4589783,4432116,3601805,3299114,2294706,4284824,5972230,6441516,4096,64,8,2,1]),(3939360,[5206531,904517,6105519,4852462,1859331,1082836,90194,3695635,1388919,2511906,4291226,2641896,4084525,16384,128,8,2,1]),(329570,[6097628,1936742,4449007,2640907,1797838,3829379,3857427,4008256,4864136,6411729,3999386,1610379,2048,32,4,2,1]),(1618480,[6140311,4683941,4820381,4453693,3936562,3655596,6029467,4348339,65536,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime29,prime71,prime823,by simp⟩
  · decide +kernel
theorem prime617 : Nat.Prime 617 := by
  apply lucas_by_trace (a:=3) (fs:=[2,2,2,7,11]) (top:=[616,194,478,164,57,556,81,9,3,1])
    (ts:=[(616,[194,478,164,57,556,81,9,3,1]),(420,[475,305,68,243,9,3,1]),(31,[225,602,336,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime7,prime11,by simp⟩
  · decide +kernel
theorem prime6848701 : Nat.Prime 6848701 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,5,37,617]) (top:=[6848700,6845000,6846851,1531170,2719884,4861429,6465896,2446909,4626528,2716511,6437820,4476360,6234153,976124,4506320,2407836,4635996,5470555,8192,64,8,2,1])
    (ts:=[(6848700,[6845000,6846851,1531170,2719884,4861429,6465896,2446909,4626528,2716511,6437820,4476360,6234153,976124,4506320,2407836,4635996,5470555,8192,64,8,2,1]),(1712829,[1712830,4131704,6348468,6668661,3874119,3838704,2754266,6222897,4300883,3880602,3644187,5118424,406170,2213735,5120188,3327076,131072,256,16,4,2,1]),(771673,[2215895,4599325,1230692,1397869,1711838,4416203,920049,4933689,1144563,4638295,6521546,1540432,5676517,6270344,1246266,1048576,1024,32,4,2,1]),(5788266,[5155335,2922725,694057,4474831,2741163,2110671,4001781,653012,6030311,6196175,1306015,6242854,4194304,2048,32,4,2,1]),(4990427,[710663,5306105,995971,1835199,1955851,315935,2221845,4985064,2097152,1024,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime5,prime37,prime617,by simp⟩
  · decide +kernel
theorem prime6878341 : Nat.Prime 6878341 := by
  apply lucas_by_trace (a:=13) (fs:=[2,2,3,3,5,7,53,103]) (top:=[6878340,3709,1777323,3497492,4057138,2862103,2621697,6182535,2862775,1981513,2274064,6876833,6676209,3800237,2726271,3372967,3412847,2217651,3048011,4826809,2197,13,1])
    (ts:=[(6878340,[3709,1777323,3497492,4057138,2862103,2621697,6182535,2862775,1981513,2274064,6876833,6676209,3800237,2726271,3372967,3412847,2217651,3048011,4826809,2197,13,1]),(4915440,[4915441,3115031,2539079,1917990,3178410,3703705,6773581,359419,5961381,3446167,2926557,10701,4296508,1710866,2688303,7067,1958475,4086483,28561,169,13,1]),(4067230,[5390411,653720,1557420,3762912,542007,1023644,3693736,1158011,2713187,3774816,1061927,808116,2467689,6347530,4003710,3806450,2781527,371293,169,13,1]),(4131838,[2707407,736675,1683371,397923,5037997,1300513,2891386,2075666,6574539,1452969,2600078,2710792,3147335,781320,2313819,5232438,843448,2197,13,1]),(584111,[3444631,5566997,6497339,3781658,4924795,4190683,5046417,6043245,3987884,242222,1942316,5848315,6116625,843448,2197,13,1]),(1776305,[2829288,115290,4465150,6033973,2167035,601552,3887397,2129963,5369837,4969377,366344,3854374,4086483,28561,169,13,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime5,prime7,prime53,prime103,by simp⟩
  · decide +kernel
theorem prime6922921 : Nat.Prime 6922921 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,5,31,1861]) (top:=[6922920,6919200,226981,1269165,5165198,2050735,5165312,3035953,221023,2124321,2819496,1024409,3976274,4860346,1535134,1551551,3762699,3758952,2731012,117649,343,7,1])
    (ts:=[(6922920,[6919200,226981,1269165,5165198,2050735,5165312,3035953,221023,2124321,2819496,1024409,3976274,4860346,1535134,1551551,3762699,3758952,2731012,117649,343,7,1]),(3282315,[3282316,1461471,543433,3304904,6336904,2297946,5078612,5212366,4773679,779972,4466160,2868122,28450,5623668,6717813,1228147,1153625,5764801,2401,49,7,1]),(3344232,[6907696,3783679,5654727,3447064,4247388,2571819,3520390,6515429,5781802,5802264,3663855,3126077,5840230,6360118,29642,685225,5558409,16807,49,7,1]),(3412888,[6440793,5611555,3138118,2837249,4881256,4257550,1816328,512859,4695614,5795505,742453,4376305,5543901,2731012,117649,343,7,1]),(3933022,[5535695,13621,3039170,2040884,2665338,5437148,1657230,5271242,823543,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime31,prime1861,by simp⟩
  · decide +kernel
theorem prime7956061 : Nat.Prime 7956061 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,5,7,19,997]) (top:=[7956060,7952072,5874065,6943439,6315046,4724283,1058847,3436419,2384110,224102,1525514,3330070,2277491,6434904,7382337,6719201,2049749,4729756,5647659,279936,216,6,1])
    (ts:=[(7956060,[7952072,5874065,6943439,6315046,4724283,1058847,3436419,2384110,224102,1525514,3330070,2277491,6434904,7382337,6719201,2049749,4729756,5647659,279936,216,6,1]),(7242637,[7242638,2421502,521823,4979239,3493583,2962544,445553,58562,7386872,3287115,1871818,112375,7113778,7035252,331341,3342124,6695725,4773749,7776,36,6,1]),(223070,[5315718,4145091,5087958,1405397,5247023,7610750,5261913,4494108,3859451,2188855,7831285,1941289,1593545,2636924,6545224,5553110,4777683,46656,216,6,1]),(2106954,[3109740,1949657,2529050,7627721,1985835,664179,1706347,2477042,7953670,2895784,4888120,1344644,5213378,4452771,3596806,4414199,1679616,1296,36,6,1]),(3808487,[3615506,6485046,6586157,414979,6848814,5758958,3452602,4389378,438546,3289860,4081116,1951827,5545587,1494416,4777683,46656,216,6,1]),(5104004,[444202,1190842,5754640,7141902,3001743,3344314,2186415,4510353,5647659,279936,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime7,prime19,prime997,by simp⟩
  · decide +kernel
theorem prime2011 : Nat.Prime 2011 := by
  apply lucas_by_trace (a:=3) (fs:=[2,3,5,67]) (top:=[2010,137,1458,1585,1801,1337,422,176,27,3,1])
    (ts:=[(2010,[137,1458,1585,1801,1337,422,176,27,3,1]),(205,[206,69,1406,675,1996,730,243,9,3,1]),(1328,[1213,783,1359,377,537,729,27,3,1]),(1116,[422,176,27,3,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime5,prime67,by simp⟩
  · decide +kernel
theorem prime8084221 : Nat.Prime 8084221 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,3,5,67,2011]) (top:=[8084220,8080200,4113958,6749215,414947,3694895,7842231,1528591,4650003,4648008,1527590,2372006,1154983,7262784,4818849,465704,3691201,3787355,5717041,823543,343,7,1])
    (ts:=[(8084220,[8080200,4113958,6749215,414947,3694895,7842231,1528591,4650003,4648008,1527590,2372006,1154983,7262784,4818849,465704,3691201,3787355,5717041,823543,343,7,1]),(7590169,[7590170,2135274,1745750,5599036,7853771,6105509,6112716,5692240,7817245,5528270,2123801,4089077,2440733,4748449,4110517,916486,5341502,7611735,16807,49,7,1]),(4370527,[445901,1711029,5472991,4569458,1582606,6363209,4244399,1383218,6689330,3884529,7701407,1332281,7879818,7472604,5701167,3371796,1100849,117649,343,7,1]),(6085006,[6216520,2289494,1745402,7604834,5329009,7181076,6161081,3850384,1281963,1374986,7717876,7470383,5436275,823543,343,7,1]),(7414342,[1070126,4633248,3767008,2669165,6651054,1585744,2258822,5717041,823543,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime67,prime2011,by simp⟩
  · decide +kernel
theorem prime8197201 : Nat.Prime 8197201 := by
  apply lucas_by_trace (a:=17) (fs:=[2,2,2,2,3,3,3,3,5,5,11,23]) (top:=[8197200,8193152,4892655,5832187,8051598,6608042,4615525,8042580,1776540,4479190,5032235,685356,1043557,2867327,3826931,3804111,4136109,6314761,554309,478623,4913,17,1])
    (ts:=[(8197200,[8193152,4892655,5832187,8051598,6608042,4615525,8042580,1776540,4479190,5032235,685356,1043557,2867327,3826931,3804111,4136109,6314761,554309,478623,4913,17,1]),(6489331,[6489332,3272014,3125885,310104,7881767,732794,6445211,3219902,3038086,209521,223302,8062849,8082306,3074836,298823,967085,1654200,7075313,1419857,289,17,1]),(6797969,[1748202,323188,2097939,6275599,5051416,7063045,1280345,1762539,4778130,3046122,8042741,3285859,4439675,1439320,4579311,8038473,3662408,7743167,4913,17,1]),(5762252,[2895867,2472042,4351761,2992987,5403302,111181,673563,8042263,3938058,1453266,7220790,6250399,6994882,4884832,2626142,5519507,1419857,289,17,1]),(1237617,[3204865,7087925,249677,4261199,1552132,3952806,7130497,1701623,6046160,4919215,5751976,5715939,782731,3529797,7075313,1419857,289,17,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime3,prime3,prime3,prime5,prime5,prime11,prime23,by simp⟩
  · decide +kernel
theorem prime8824201 : Nat.Prime 8824201 := by
  apply lucas_by_trace (a:=17) (fs:=[2,2,2,3,5,5,7,11,191]) (top:=[8824200,4201,377658,3223389,6793185,6509073,2555306,4456223,6865892,6262008,7661604,638088,5605023,3174758,6802766,4171643,294392,8748552,1369984,4638651,83521,289,17,1])
    (ts:=[(8824200,[4201,377658,3223389,6793185,6509073,2555306,4456223,6865892,6262008,7661604,638088,5605023,3174758,6802766,4171643,294392,8748552,1369984,4638651,83521,289,17,1]),(8403859,[8403860,1016542,1344852,8694621,3143603,6199377,1695112,485233,6029419,8549514,546154,4674895,1388116,1156499,1950468,5511786,7775466,5605381,1419857,289,17,1]),(7299657,[7824099,6984427,4730436,5967325,845642,1480541,2558102,1494180,6624379,5761995,6781619,5539232,7255428,64721,4143440,6447392,5126326,6489167,4913,17,1]),(3253743,[8372585,7528082,2080831,8203970,3004058,2807879,2444508,8620176,5956593,6740368,3290461,3677767,6455683,5193444,6236580,6690230,8263459,83521,289,17,1]),(8377211,[8346265,6618422,2969716,841651,2856678,2608255,7070450,7663966,8171208,6605037,5615931,8660667,7635559,136537,5762620,7049467,6489167,4913,17,1]),(7312417,[6891787,330023,1324818,4676391,7179657,7188133,5949570,2012081,6685353,5458352,7775466,5605381,1419857,289,17,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime5,prime7,prime11,prime191,by simp⟩
  · decide +kernel
theorem prime8993041 : Nat.Prime 8993041 := by
  apply lucas_by_trace (a:=19) (fs:=[2,2,2,2,3,5,7,53,101]) (top:=[8993040,8988800,6001189,5963845,8919486,969210,6588865,965723,1837079,2556029,4254309,2195538,1490009,8924098,7067237,1765672,3431935,5820350,7414444,4701633,130321,361,19,1])
    (ts:=[(8993040,[8988800,6001189,5963845,8919486,969210,6588865,965723,1837079,2556029,4254309,2195538,1490009,8924098,7067237,1765672,3431935,5820350,7414444,4701633,130321,361,19,1]),(4205065,[4205066,480362,6608305,660288,6116128,70871,4505645,3791114,4498820,103079,5831053,841064,6002484,8002528,5946543,3338051,8859301,8448762,2476099,361,19,1]),(5082007,[3176248,1043908,5030216,5375415,2529691,1951582,5240723,411066,1924898,4972897,3839550,6861350,6661957,3050378,739147,6261524,1362183,2080676,6859,19,1]),(6247979,[3505614,8418997,7172360,7636369,1628644,6836781,1754651,1977064,7713087,5241044,5643971,3971943,7724930,1704333,932264,5681107,8393658,130321,361,19,1]),(2298707,[1727119,157466,5594957,6657779,8829681,5732982,1238212,8014766,8544307,1343234,254275,3804787,24541,6597805,2476099,361,19,1]),(3487740,[5206509,5994902,834883,2513910,102798,8543035,8311707,2697785,3279749,7009231,6585875,466279,6597805,2476099,361,19,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime5,prime7,prime53,prime101,by simp⟩
  · decide +kernel
theorem prime9197761 : Nat.Prime 9197761 := by
  apply lucas_by_trace (a:=23) (fs:=[2,2,2,2,2,2,3,5,11,13,67]) (top:=[9197760,9193472,5751462,7291428,6259214,2636676,2930662,1298258,1961211,6225366,5897410,744802,636603,2996839,7612733,6457206,7258415,1600808,5211467,1248127,279841,529,23,1])
    (ts:=[(9197760,[9193472,5751462,7291428,6259214,2636676,2930662,1298258,1961211,6225366,5897410,744802,636603,2996839,7612733,6457206,7258415,1600808,5211467,1248127,279841,529,23,1]),(2222817,[2222818,4781717,5990110,7311138,1211989,8876127,1792278,6960271,3541044,3189702,7943394,4429882,869274,9154647,931461,5895348,606417,457798,6436343,529,23,1]),(3527585,[2234895,2681833,198486,9015920,6608892,8475445,5456590,3804550,2223123,797692,3629954,4954850,8080290,2128917,3108308,1141637,5382861,1653877,12167,23,1]),(651081,[3149575,8600724,7896002,1558374,8233188,490682,8600665,973031,6491519,4525832,3699730,4915231,5275060,1811920,8070719,1331593,871713,12167,23,1]),(723159,[5763371,4681708,1921983,2794813,9163009,4430452,2097137,9129701,6473995,7133742,196635,6370446,3704488,460108,3548109,7218152,6436343,529,23,1]),(876720,[4626065,7752500,8384541,8531267,8134219,860107,6702949,3379514,6724063,7795049,779235,4819245,5425320,1248127,279841,529,23,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime3,prime5,prime11,prime13,prime67,by simp⟩
  · decide +kernel
theorem prime9456901 : Nat.Prime 9456901 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,5,29,1087]) (top:=[9456900,4349,9454726,5588037,4395804,9437339,8496850,901051,8369179,2503315,8523528,2209843,7501112,7604008,3583029,5767200,4032231,5634070,262144,512,16,4,2,1])
    (ts:=[(9456900,[4349,9454726,5588037,4395804,9437339,8496850,901051,8369179,2503315,8523528,2209843,7501112,7604008,3583029,5767200,4032231,5634070,262144,512,16,4,2,1]),(1560015,[1560016,5549683,5904226,2370080,8740508,191318,5114622,4633441,1834262,8649027,5982740,8875611,3720119,6520979,136931,2312280,7320315,4096,64,8,2,1]),(2588928,[1762210,5083706,5013841,2989974,3197385,6101712,3621718,1340111,5816337,9205850,212267,328580,3121993,3944637,1774735,3642228,16384,128,8,2,1]),(35197,[7082562,5799815,6922477,744046,1018414,3923337,879970,1940707,8453678,7899182,2356917,5452914,7244956,524288,512,16,4,2,1]),(3687133,[6444936,7900452,7120562,8123369,2189865,1784433,1603648,3068484,65536,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime5,prime29,prime1087,by simp⟩
  · decide +kernel
theorem prime10401361 : Nat.Prime 10401361 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,2,3,5,19,2281]) (top:=[10401360,10396800,9695584,1987102,4360991,9993178,4369265,7750748,6570891,5146695,5847313,1860898,6758122,7524823,8805983,1897273,8451665,9092219,559665,9149524,2401,49,7,1])
    (ts:=[(10401360,[10396800,9695584,1987102,4360991,9993178,4369265,7750748,6570891,5146695,5847313,1860898,6758122,7524823,8805983,1897273,8451665,9092219,559665,9149524,2401,49,7,1]),(9022380,[9022381,3291064,7225278,5317363,4084677,6925928,7956490,9435162,8946569,3664522,5560174,9207304,8720161,7946055,117483,5520250,3084463,332692,117649,343,7,1]),(7103246,[10214675,3121274,8750004,5890833,5317660,6424367,8486190,5924164,3704044,9313844,9452713,2288012,1123083,4269527,2455516,186417,5900547,823543,343,7,1]),(9861873,[9011816,7388951,4345326,4801669,8378271,1614628,6955234,1946451,7939635,4066056,474436,593555,10133108,9134433,10099746,5764801,2401,49,7,1]),(2294450,[2251673,9104387,6936847,1383099,7915222,5662503,328694,8290056,5764801,2401,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime5,prime19,prime2281,by simp⟩
  · decide +kernel
theorem prime787 : Nat.Prime 787 := by
  apply lucas_by_trace (a:=2) (fs:=[2,3,131]) (top:=[786,567,158,278,737,161,64,8,2,1])
    (ts:=[(786,[567,158,278,737,161,64,8,2,1]),(379,[380,745,579,215,256,16,4,2,1]),(64,[8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime131,by simp⟩
  · decide +kernel
theorem prime11143921 : Nat.Prime 11143921 := by
  apply lucas_by_trace (a:=19) (fs:=[2,2,2,2,3,5,59,787]) (top:=[11143920,11139200,8757536,6492586,3538572,8919912,10013050,5958911,7014146,6440469,2858478,8506440,10085186,5790282,4812710,3718787,3837754,9466217,11124788,4097310,2476099,361,19,1])
    (ts:=[(11143920,[11139200,8757536,6492586,3538572,8919912,10013050,5958911,7014146,6440469,2858478,8506440,10085186,5790282,4812710,3718787,3837754,9466217,11124788,4097310,2476099,361,19,1]),(2524991,[2524992,7630962,2161328,3421343,8048001,9936744,6025735,8448049,5454503,4877910,616110,3282063,145254,8173784,1712317,2338253,4993282,4561795,2358059,6859,19,1]),(2545122,[6502240,7472510,8048666,10724911,6654611,4942336,5619954,2271423,1776333,5451574,2090469,4877978,1036786,3002495,2665811,8711808,8365658,227437,130321,361,19,1]),(3414298,[2088175,5055044,4373539,10626434,5818094,1960638,4135864,9339562,10069059,8723970,6433016,3667036,4236908,10985364,2476099,361,19,1]),(6570069,[8612101,361099,10348730,7990392,1367081,594388,3756591,7747854,10233681,9624449,2470197,6859,19,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime5,prime59,prime787,by simp⟩
  · decide +kernel
theorem prime11524801 : Nat.Prime 11524801 := by
  apply lucas_by_trace (a:=11) (fs:=[2,2,2,2,2,2,3,5,5,7,7,7,7]) (top:=[11524800,11520000,1828929,1669434,5540503,7317390,23130,1024840,10462683,804623,2393909,5418153,8410445,11240127,9526086,4748574,9022345,9279634,830313,6622351,161051,121,11,1])
    (ts:=[(11524800,[11520000,1828929,1669434,5540503,7317390,23130,1024840,10462683,804623,2393909,5418153,8410445,11240127,9526086,4748574,9022345,9279634,830313,6622351,161051,121,11,1]),(5765340,[5765341,8350139,8235773,10611325,7369790,7551541,4252469,5540108,9626986,4716052,393624,8139798,3167722,9264944,5682276,8404288,7170506,11214979,7962370,1331,11,1]),(4462796,[8941494,4562328,5068306,5418455,148034,4773661,9420451,2606077,10745215,1880812,5970024,5555245,10818389,2873100,282000,7373636,2519754,6912463,14641,121,11,1]),(6920160,[2692607,6692454,9265415,7794727,6982525,8637558,755260,9028140,9639297,6358469,3838189,5720872,8517034,9107597,6052574,9472379,6093202,1771561,1331,11,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime3,prime5,prime5,prime7,prime7,prime7,prime7,by simp⟩
  · decide +kernel
theorem prime12545041 : Nat.Prime 12545041 := by
  apply lucas_by_trace (a:=13) (fs:=[2,2,2,2,3,5,167,313]) (top:=[12545040,5009,10947433,7723593,9798089,11843774,8755735,8375871,8316849,6748954,4101328,1848917,10181440,8383808,11066945,4158099,5328740,11772554,7387351,926859,371293,169,13,1])
    (ts:=[(12545040,[5009,10947433,7723593,9798089,11843774,8755735,8375871,8316849,6748954,4101328,1848917,10181440,8383808,11066945,4158099,5328740,11772554,7387351,926859,371293,169,13,1]),(4194006,[4194007,5167621,7333682,3045949,7272678,11229572,10798092,171035,8849760,5000654,9915108,3840286,912101,6276594,1125257,571228,5572837,1983389,23312,2197,13,1]),(8768942,[5826678,8474159,718278,593213,6335270,10166081,9872979,5138345,3745487,10275344,10500406,1103364,10547963,11264353,3412194,10076589,6713114,3939728,28561,169,13,1]),(4062639,[11321033,2669106,12465037,6757518,11745509,12402077,3973027,5883660,7172230,726733,1395783,4376406,3939728,28561,169,13,1]),(11155488,[3164915,7280721,6022777,9674837,11873177,4277969,11309856,8962689,12133941,5545247,6713114,3939728,28561,169,13,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime5,prime167,prime313,by simp⟩
  · decide +kernel
theorem prime12605221 : Nat.Prime 12605221 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,3,3,5,31,251]) (top:=[12605220,5021,12602710,9223556,7955351,705078,571943,87042,12470353,12128160,1133843,394030,10080529,1250989,5879194,12028052,11915222,1018805,4171995,4096,64,8,2,1])
    (ts:=[(12605220,[5021,12602710,9223556,7955351,705078,571943,87042,12470353,12128160,1133843,394030,10080529,1250989,5879194,12028052,11915222,1018805,4171995,4096,64,8,2,1]),(12555897,[12555898,8156605,2251480,1073720,10319193,1422321,4827836,6282642,9554371,7099551,4399552,10616204,9410982,8925188,3207947,11154064,9192156,65536,256,16,4,2,1]),(10695905,[8470622,2974320,12282368,7239402,729725,3320009,2440954,6581001,8562716,10390515,961321,723260,8311002,4342019,5725240,8457818,524288,512,16,4,2,1]),(2063974,[7152758,7891318,4961888,12230068,5019287,3079397,1041011,8573264,7458662,10413028,876847,7085229,2037610,4171995,4096,64,8,2,1]),(3407463,[11873969,130977,5786805,6132897,4412690,228860,5052365,3370517,9845225,2037610,4171995,4096,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime3,prime3,prime5,prime31,prime251,by simp⟩
  · decide +kernel
theorem prime13944481 : Nat.Prime 13944481 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,2,2,3,5,11,19,139]) (top:=[13944480,5281,1570576,1863782,494093,8311399,9059311,12783470,8836939,7532957,8800726,11291916,13141024,12066486,11548603,11695414,13658359,13148792,7977,2756419,117649,343,7,1])
    (ts:=[(13944480,[5281,1570576,1863782,494093,8311399,9059311,12783470,8836939,7532957,8800726,11291916,13141024,12066486,11548603,11695414,13658359,13148792,7977,2756419,117649,343,7,1]),(6092785,[6092786,7864563,883156,8815810,3804915,7011836,9016778,3267908,13428924,8208306,6177271,2272037,3994315,13617192,7149723,8505702,6323635,8478025,5764801,2401,49,7,1]),(10103726,[4768769,10297576,7803197,4132300,2161953,4275575,3218650,8270349,1042296,473434,7740476,12071258,1366988,2241973,4541777,9742140,10740246,3585629,16807,49,7,1]),(10342399,[7352399,13161872,9248104,9443469,9109754,13395361,2827447,6497372,13019378,197410,3284393,10778075,8880485,10479051,7612250,11033276,12464645,2401,49,7,1]),(7025608,[737995,4471155,1135902,13842962,5302654,9119973,12128699,10896323,6845715,7749216,4733150,2229978,222435,3252506,5459317,11154922,16807,49,7,1]),(10532516,[3787353,11014151,9116060,8807040,9504404,1359958,6383449,13661782,13008695,871118,357546,2561394,8362049,117649,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime3,prime5,prime11,prime19,prime139,by simp⟩
  · decide +kernel
theorem prime907 : Nat.Prime 907 := by
  apply lucas_by_trace (a:=2) (fs:=[2,3,151]) (top:=[906,540,83,764,643,58,128,8,2,1])
    (ts:=[(906,[540,83,764,643,58,128,8,2,1]),(384,[385,343,882,21,512,16,4,2,1]),(64,[8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime151,by simp⟩
  · decide +kernel
theorem prime14802241 : Nat.Prime 14802241 := by
  apply lucas_by_trace (a:=14) (fs:=[2,2,2,2,2,2,3,5,17,907]) (top:=[14802240,5441,8970098,14020869,14612665,6820866,7192758,3108015,11209211,495486,14740941,7443560,8104391,10374466,12334532,9312044,239127,4239447,12650622,2631934,1797817,2744,14,1])
    (ts:=[(14802240,[5441,8970098,14020869,14612665,6820866,7192758,3108015,11209211,495486,14740941,7443560,8104391,10374466,12334532,9312044,239127,4239447,12650622,2631934,1797817,2744,14,1]),(9453415,[9453416,1756460,6082352,4916094,4473684,7676753,7923581,12770160,1316218,12582316,4032080,6816093,8345363,7726850,721542,9857629,2506918,9070514,11920589,38416,196,14,1]),(1280434,[12061232,7724278,1981460,10926079,6739888,10893282,5743142,5230698,7260042,9291822,10414560,834384,7820930,5604156,14164304,12032251,8112684,12483607,537824,196,14,1]),(5872505,[316711,6185929,7531799,1368855,1255599,1239910,14363253,613133,6242325,5795188,6129307,331916,14130459,11227297,10486530,4417207,7529536,2744,14,1]),(5433636,[14066464,4506623,2601533,1299882,9310471,10234168,7973956,1985094,2051623,7242594,1797817,2744,14,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime3,prime5,prime17,prime907,by simp⟩
  · decide +kernel
theorem prime16068781 : Nat.Prime 16068781 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,3,3,3,5,7,13,109]) (top:=[16068780,16063112,4572376,6148544,4766042,5977766,8377953,6150602,12106796,6226566,3367919,14292903,3190352,10260157,3753573,12215720,12873841,15920474,4027528,12452516,279936,216,6,1])
    (ts:=[(16068780,[16063112,4572376,6148544,4766042,5977766,8377953,6150602,12106796,6226566,3367919,14292903,3190352,10260157,3753573,12215720,12873841,15920474,4027528,12452516,279936,216,6,1]),(11993903,[11993904,6423696,8963703,4054557,13527743,13935868,2959032,10676635,15857971,13923909,4193399,4605851,15365994,743322,11129102,6851748,11606003,290110,12259833,7776,36,6,1]),(5413268,[15298200,10397358,14698787,549810,7292095,3566916,1690813,8852173,11618793,2851819,12862649,864595,13462517,1309311,7681855,5490668,6400597,7496901,46656,216,6,1]),(14181454,[6014133,5441467,11665132,2117877,13021319,8537968,11706469,6011744,15610391,6463026,11806918,10832098,9694875,764439,12666481,3559,14433489,1679616,1296,36,6,1]),(10851655,[15001821,14621792,13978250,6375159,4412603,7502100,10828136,6213759,8546779,695528,5576907,15173738,2923371,8997507,128124,6257029,10077696,1296,36,6,1]),(4511701,[2444083,3613511,10401371,4892226,6596093,9013132,6410894,14352685,7761005,4431014,11723762,3559,14433489,1679616,1296,36,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime3,prime3,prime5,prime7,prime13,prime109,by simp⟩
  · decide +kernel
theorem prime17105401 : Nat.Prime 17105401 := by
  apply lucas_by_trace (a:=14) (fs:=[2,2,2,3,3,5,5,13,17,43]) (top:=[17105400,5849,10948697,5212896,9305941,8655106,17088619,6344440,1571070,2375771,3085341,7196253,12853513,10261860,918699,11166632,736258,15135794,2178914,5493158,4724570,38416,196,14,1])
    (ts:=[(17105400,[5849,10948697,5212896,9305941,8655106,17088619,6344440,1571070,2375771,3085341,7196253,12853513,10261860,918699,11166632,736258,15135794,2178914,5493158,4724570,38416,196,14,1]),(15800844,[15800845,1345047,14179623,16506922,8151730,10153698,8748657,4498704,12552571,8939177,8275697,16312948,638760,11158856,9406343,8745265,11603530,9979878,2324066,537824,196,14,1]),(4094972,[7471897,15261493,2846270,2789133,6246963,16258675,6060408,8392230,1878267,4292782,10172401,13974411,1134106,8260498,3110523,16137518,16758088,14027932,7529536,2744,14,1]),(14543099,[4253920,2726943,849477,13774047,17068280,3844235,12796110,11753693,13347102,7416917,15478057,9173992,11323611,7970058,7970957,12930992,2324066,537824,196,14,1]),(3183610,[16550652,4738320,10185245,13955098,7355396,11654910,9221121,4665289,12269724,11984219,11604881,1601237,15508759,14996117,16941973,12610512,2781098,2744,14,1]),(472341,[1229842,8934912,8534781,5160831,464145,3780444,9867016,4514586,10591658,10366470,4070441,4000894,7944885,16143632,10776510,7529536,2744,14,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime3,prime5,prime5,prime13,prime17,prime43,by simp⟩
  · decide +kernel
theorem prime18174421 : Nat.Prime 18174421 := by
  apply lucas_by_trace (a:=10) (fs:=[2,2,3,3,5,11,67,137]) (top:=[18174420,18168392,17613272,14657188,16299420,4372802,11528766,18052383,16417571,1460555,17518754,16736767,16466998,1727742,1044304,3216572,761456,17003886,755666,4475082,9127895,10000,100,10,1])
    (ts:=[(18174420,[18168392,17613272,14657188,16299420,4372802,11528766,18052383,16417571,1460555,17518754,16736767,16466998,1727742,1044304,3216572,761456,17003886,755666,4475082,9127895,10000,100,10,1]),(5110019,[5110020,2660956,14905901,2533242,16824707,3752671,16600666,9410388,755534,7800988,8687072,10429010,16665074,17307610,17939557,4281524,10122317,12491591,4335658,100000,100,10,1]),(11999942,[16083098,17135298,5536407,17620896,14052981,15868221,2360109,993927,7229142,5806761,11692831,9024716,10399510,6664984,2864437,17482212,3114467,15554117,1000000,1000,10,1]),(3988504,[6612486,6451063,2477632,15341170,11824537,13007001,2661672,4977497,2832810,17421168,11893626,4706135,9282003,8012314,9819451,13298472,7007738,1000000,1000,10,1]),(17657626,[7176530,15533432,7307623,12227356,14750720,16056440,766002,8656041,12748867,13116330,17514036,15174471,7345335,14987045,9127895,10000,100,10,1]),(5611448,[5059501,5732852,11872400,2970253,4108012,2899212,9571137,18006444,16406181,12448818,9057211,9821744,14987045,9127895,10000,100,10,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime5,prime11,prime67,prime137,by simp⟩
  · decide +kernel
theorem prime18611101 : Nat.Prime 18611101 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,3,5,5,61,113]) (top:=[18611100,18605000,18608051,5826717,7885400,13766036,2902261,14380330,12971908,12300115,234776,15353484,18029752,17868964,1234714,9767946,13953853,10285147,3645922,131072,256,16,4,2,1])
    (ts:=[(18611100,[18605000,18608051,5826717,7885400,13766036,2902261,14380330,12971908,12300115,234776,15353484,18029752,17868964,1234714,9767946,13953853,10285147,3645922,131072,256,16,4,2,1]),(12322850,[12322851,11470911,2594381,1237760,3351857,2183385,6765554,1637953,5682181,15899691,9216394,18299166,12548765,13936477,2774945,15724375,7593510,8388608,2048,32,4,2,1]),(6394191,[2310219,5134473,8050101,6264684,4732340,1775355,3250100,11756723,7293302,15168425,3515089,11782447,6266821,9833218,16154434,16768112,7880042,16384,128,8,2,1]),(8242430,[1572866,8521040,13047502,15705957,17291395,1323333,10423173,1903902,12352804,1169765,18038589,15673544,14583688,262144,512,16,4,2,1]),(5495332,[85555,13380430,9362229,11881253,7652590,11417447,1662916,1103152,12680841,18600675,16718463,5002898,1048576,1024,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime3,prime5,prime5,prime61,prime113,by simp⟩
  · decide +kernel
theorem prime19350421 : Nat.Prime 19350421 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,5,17,61,311]) (top:=[19350420,6221,3818595,6053027,6007749,7927970,13951119,1868412,18604588,12349129,15026151,8328274,11346575,11197201,4556996,10860972,13015764,10472996,4912654,7365914,10077696,1296,36,6,1])
    (ts:=[(19350420,[6221,3818595,6053027,6007749,7927970,13951119,1868412,18604588,12349129,15026151,8328274,11346575,11197201,4556996,10860972,13015764,10472996,4912654,7365914,10077696,1296,36,6,1]),(14203557,[14203558,13044610,3417191,8203872,19217208,14790481,9459834,7837864,15444806,9954846,7419981,19228947,13397457,19122499,8646935,10811652,14976893,606624,9535184,46656,216,6,1]),(12523,[6178886,6313649,10317097,15208273,8290056,5320800,7983593,6891744,19301228,869183,10450860,5745785,6641248,2507566,1593931,2363788,14955921,14309467,279936,216,6,1]),(7124499,[9188169,3407497,13412994,7107143,4688072,12467738,2328266,14418374,17881318,9557033,3394544,10267088,13628508,6876286,1211486,14127933,1679616,1296,36,6,1]),(15967722,[2344066,9526988,17014480,14896939,3244807,17578594,13961507,11884756,12420479,14571271,12739330,8357695,2701755,5494642,10077696,1296,36,6,1]),(13116238,[7489877,5826531,16067340,18969613,19185595,7961716,15103192,2123580,15331939,14182728,12333842,8455118,279936,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime17,prime61,prime311,by simp⟩
  · decide +kernel
theorem prime19851301 : Nat.Prime 19851301 := by
  apply lucas_by_trace (a:=11) (fs:=[2,2,3,3,5,5,7,23,137]) (top:=[19851300,19845000,2604226,3538162,174799,16330910,4686419,15272528,6301058,15242641,18015969,6526666,10276237,17382939,1865244,4682011,19005766,4129263,14118947,10912646,15494173,14641,121,11,1])
    (ts:=[(19851300,[19845000,2604226,3538162,174799,16330910,4686419,15272528,6301058,15242641,18015969,6526666,10276237,17382939,1865244,4682011,19005766,4129263,14118947,10912646,15494173,14641,121,11,1]),(14145838,[14145839,583748,11141868,14342071,703835,9471229,17700580,3745776,4510841,10974956,8818665,4190135,5200653,14704050,3638066,15928140,10614567,13133190,17093825,1771561,1331,11,1]),(9129340,[14199052,4884819,6705907,2318808,1620980,15489807,5221990,2360801,10964211,1463071,6768145,8995206,18956614,1674140,17993499,17714669,16815043,2290129,19487171,1331,11,1]),(4594512,[15407277,10370731,18771585,3195101,6248648,15300095,2775427,10822724,8983158,8589915,10103744,4989305,5780707,2049125,18529364,16011471,13430795,11625495,161051,121,11,1]),(15897638,[4800667,7556397,6116507,4252114,18509748,6099945,14507704,14321455,2859616,4307049,1600598,2680965,18057318,13879343,5505983,9370366,1771561,1331,11,1]),(15735168,[11708110,3972396,14926924,14761979,6674075,7042261,15973988,10574379,11107376,17820023,12174634,4710375,19038696,15845871,14641,121,11,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime5,prime5,prime7,prime23,prime137,by simp⟩
  · decide +kernel
theorem prime211 : Nat.Prime 211 := by
  apply lucas_by_trace (a:=2) (fs:=[2,3,5,7]) (top:=[210,59,103,174,64,8,2,1])
    (ts:=[(210,[59,103,174,64,8,2,1]),(196,[197,41,45,16,4,2,1]),(107,[23,180,32,4,2,1]),(171,[63,128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime3,prime5,prime7,by simp⟩
  · decide +kernel
theorem prime20028121 : Nat.Prime 20028121 := by
  apply lucas_by_trace (a:=23) (fs:=[2,2,2,3,5,7,113,211]) (top:=[20028120,20021792,7188053,7305627,14993968,1577139,8654803,866094,1500534,5035488,8021659,16070430,15359940,14856608,14671437,19401685,10179674,11769755,11261948,2830898,3711812,279841,529,23,1])
    (ts:=[(20028120,[20021792,7188053,7305627,14993968,1577139,8654803,866094,1500534,5035488,8021659,16070430,15359940,14856608,14671437,19401685,10179674,11769755,11261948,2830898,3711812,279841,529,23,1]),(12345138,[12345139,2678381,2145653,279341,5695221,8956137,16699560,13699531,275500,18782979,19425749,9018499,3546602,265787,4380296,3470873,18118497,9745538,18231870,7839042,12167,23,1]),(2811423,[19310161,6271271,14077726,13694505,14916837,8672743,14694247,10874359,9716268,4107788,14785048,4911886,7840280,9290882,3309778,5564741,13774417,15722215,44877,12167,23,1]),(11010960,[12633421,10707366,3022863,6678846,14583350,6128060,7768026,8677932,9356108,1057885,1777289,6236112,14448266,13722439,7401157,4681085,15464088,5259192,6436343,529,23,1]),(6010223,[10377015,16713303,13060960,8036084,18525942,15754504,2405018,7974814,12488516,5821355,9900456,4681085,15464088,5259192,6436343,529,23,1]),(5138727,[14523875,8666370,13225168,10802989,17301697,5473661,2887301,5266391,7149632,19981497,14813192,9029184,792690,6436343,529,23,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime7,prime113,prime211,by simp⟩
  · decide +kernel
theorem prime3181 : Nat.Prime 3181 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,3,5,53]) (top:=[3180,2899,2739,3134,2450,2227,2508,2304,3133,343,7,1])
    (ts:=[(3180,[2899,2739,3134,2450,2227,2508,2304,3133,343,7,1]),(440,[441,21,2857,1895,849,145,829,2401,49,7,1]),(425,[1448,164,2693,601,2020,2622,2401,49,7,1]),(2280,[494,1384,2845,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime53,by simp⟩
  · decide +kernel
theorem prime20231161 : Nat.Prime 20231161 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,5,53,3181]) (top:=[20231160,20224800,15269057,14862656,8886467,10550498,4536758,16846307,17104623,17687124,13864183,5772317,9694960,15747086,15270242,11471813,4345470,5068123,616863,7441246,20122446,2401,49,7,1])
    (ts:=[(20231160,[20224800,15269057,14862656,8886467,10550498,4536758,16846307,17104623,17687124,13864183,5772317,9694960,15747086,15270242,11471813,4345470,5068123,616863,7441246,20122446,2401,49,7,1]),(6216023,[6216024,8433709,1047659,11136336,7144766,2519570,11527324,3755301,20223133,5894772,544940,7349166,12628178,14168186,16982045,422912,3719551,12351862,3173077,117649,343,7,1]),(7726148,[13553825,8027341,7632591,9375891,6988454,10260396,6042437,3228583,16590220,11028346,6856065,3740906,16767063,12066900,1956613,5520238,5801613,16113878,823543,343,7,1]),(3616570,[3029954,3051607,16873414,6264742,9668419,1916459,14783149,11802709,6775572,8810698,6802230,17871863,576810,2316483,14904126,16807,49,7,1]),(19584275,[192412,19919634,12555450,12548104,1056801,2478518,15765381,16215381,3173077,117649,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime53,prime3181,by simp⟩
  · decide +kernel
theorem prime21654781 : Nat.Prime 21654781 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,7,47,1097]) (top:=[21654780,21648200,21651491,17370229,3299674,10929165,13934344,9521650,17489953,3331757,12178475,14077432,11111439,14608397,14892694,3755231,10030214,16407381,1899783,1048576,1024,32,4,2,1])
    (ts:=[(21654780,[21648200,21651491,17370229,3299674,10929165,13934344,9521650,17489953,3331757,12178475,14077432,11111439,14608397,14892694,3755231,10030214,16407381,1899783,1048576,1024,32,4,2,1]),(4358423,[4358424,11851719,8108362,5256770,19101556,18078745,9816150,711227,14787803,14650671,1763750,5113397,17689437,8490954,5211245,7579707,8124375,4289042,8192,64,8,2,1]),(634799,[1725691,19299564,17384976,3913998,20599703,13715337,15458346,13446383,10360509,5515466,4953697,21258191,15854349,13831143,16509799,7848192,14641316,65536,256,16,4,2,1]),(21479694,[444668,3982677,8467770,15235471,13334557,15175059,20274098,8037721,497037,21068148,17408196,7792700,3989821,11755298,9847133,13312207,8388608,2048,32,4,2,1]),(7928648,[15676716,21504083,14703779,6380492,13219806,3837560,7951880,12801830,3314807,16412248,18415577,8664047,16248750,8578084,16384,128,8,2,1]),(20923613,[8102049,12367602,4802280,13973657,11834166,15408357,20327402,5249714,13771711,524288,512,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime7,prime47,prime1097,by simp⟩
  · decide +kernel
theorem prime23317621 : Nat.Prime 23317621 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,569,683]) (top:=[23317620,6829,3415,80946,19624707,14890855,6044309,21690317,3769747,21296461,11921847,7653551,22544852,14529080,12994029,22440423,17046680,16473952,20339998,4194304,2048,32,4,2,1])
    (ts:=[(23317620,[6829,3415,80946,19624707,14890855,6044309,21690317,3769747,21296461,11921847,7653551,22544852,14529080,12994029,22440423,17046680,16473952,20339998,4194304,2048,32,4,2,1]),(15420203,[15420204,21127770,6611762,18005565,15301444,21000615,20817946,3201814,4000483,8162181,23238518,19857745,15654135,20282633,10231524,7854060,13493421,565629,16384,128,8,2,1]),(17687204,[14499929,13338584,19924191,13426764,7193919,12253912,16337721,13703210,8903261,10143937,6356694,4273225,2995866,15652679,9086321,6290646,12882635,131072,256,16,4,2,1]),(810619,[4455118,12061300,10257571,17220738,21141792,1601469,13741411,6229453,2979054,15844763,1048576,1024,32,4,2,1]),(6519699,[558086,13866444,22925108,14265547,16422688,17184037,23014985,5255103,1653934,9050064,65536,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime569,prime683,by simp⟩
  · decide +kernel
theorem prime23399641 : Nat.Prime 23399641 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,3,5,11,19,311]) (top:=[23399640,6841,13088891,9884428,9754380,12680218,10826232,14736496,13595931,10107793,5476494,23325752,20441124,5225785,8108434,16131861,9186128,3875076,21489113,22954794,11756899,16807,49,7,1])
    (ts:=[(23399640,[6841,13088891,9884428,9754380,12680218,10826232,14736496,13595931,10107793,5476494,23325752,20441124,5225785,8108434,16131861,9186128,3875076,21489113,22954794,11756899,16807,49,7,1]),(18646664,[18646665,13014308,10195043,6913596,19452555,7474629,8977814,15057172,13487279,3668644,21641597,15620866,18294642,1024413,8318493,14073478,6038007,17546216,7878105,823543,343,7,1]),(18419715,[4602376,1021043,12663762,9608011,20148967,15475291,16806049,1121864,8561910,6133128,1727378,16118033,18079980,10599603,19174660,14790208,1836805,11231300,5764801,2401,49,7,1]),(9612011,[13707451,22204857,9793953,17216824,16740874,15058525,16146044,7709177,20465717,9579794,3911874,9978820,18052808,14333814,19940273,4644351,11632889,5764801,2401,49,7,1]),(14618107,[2924356,9116655,18698611,448288,6033064,14279533,23016778,18035173,11555670,7309912,907475,5926678,20230658,14034011,19804522,8420177,16953966,2401,49,7,1]),(18454875,[10286810,15125764,12931703,11518149,16855461,7910458,15652586,19647576,11264813,22730962,12857635,8420177,16953966,2401,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime3,prime5,prime11,prime19,prime311,by simp⟩
  · decide +kernel
theorem prime24985381 : Nat.Prime 24985381 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,5,7,19,31,101]) (top:=[24985380,24978312,1476492,2908999,21260799,14435064,24017669,24420127,2000196,14241745,6368041,10566812,2724312,16702128,18195665,1423809,2152911,24320123,20070404,553300,13001722,7776,36,6,1])
    (ts:=[(24985380,[24978312,1476492,2908999,21260799,14435064,24017669,24420127,2000196,14241745,6368041,10566812,2724312,16702128,18195665,1423809,2152911,24320123,20070404,553300,13001722,7776,36,6,1]),(24558393,[24558394,4852929,21699959,20567979,11804178,19338585,14441550,22764592,7134065,7802574,15901885,10970532,13306291,11998447,20732693,7414011,23845259,286505,10084918,279936,216,6,1]),(23395149,[1535755,13743647,5149470,23414645,8334446,4160064,17278386,1829172,11070703,13854094,8727787,23984376,21018188,6621789,9134296,12092757,24976051,2699465,10077696,1296,36,6,1]),(8525904,[21574633,3429073,9208141,5937255,16049124,19103618,1444904,23378962,23349683,897684,24352972,24839652,8992845,12728408,59091,15959436,17486132,18325134,46656,216,6,1]),(13678384,[23256974,19640974,16311880,11364629,806307,5855712,6146706,15560035,4152704,5907513,15883912,3373360,11404953,6379185,24649501,16196790,10495414,7776,36,6,1]),(9559413,[16903754,18987005,14113023,20650324,6298119,13710822,3688989,16529196,5016883,23958766,1149756,4983996,6216558,22943876,3319800,3054189,46656,216,6,1]),(407717,[15121438,6594145,8157753,10035999,106337,21386701,8074234,4104802,24171568,17808961,5675236,14106835,4211981,10084918,279936,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime7,prime19,prime31,prime101,by simp⟩
  · decide +kernel
theorem prime28042561 : Nat.Prime 28042561 := by
  apply lucas_by_trace (a:=22) (fs:=[2,2,2,2,2,2,3,3,5,7,13,107]) (top:=[28042560,7489,17053832,8829802,23969129,13111219,15702238,5870563,15211806,4811773,4246241,2479318,18916602,9877090,27352931,2596112,20650223,17255600,9058325,14003760,26106908,1209660,10648,22,1])
    (ts:=[(28042560,[7489,17053832,8829802,23969129,13111219,15702238,5870563,15211806,4811773,4246241,2479318,18916602,9877090,27352931,2596112,20650223,17255600,9058325,14003760,26106908,1209660,10648,22,1]),(20630147,[20630148,15340227,3312029,8429521,24183279,25159355,11199080,23277119,10381953,6204347,542687,9051091,23765200,10186226,18781701,28002142,26869534,23228206,9882202,24624220,234256,484,22,1]),(7804075,[3797057,24762310,19947567,7134975,16484840,21184083,11965695,20259918,10030954,20160362,27853889,10491616,27438046,14186822,22883462,4590728,23930006,23658601,34055,5153632,484,22,1]),(11023616,[22843651,22230984,24579707,3928917,27660727,26832456,18749179,469936,14463584,11074529,16718421,8800395,3842526,717384,12231517,11904570,17974219,16591022,26612520,10648,22,1]),(17828719,[24251312,10520563,26198735,11099005,2215652,529872,23678535,2630691,20781478,21263120,8341633,26970534,6585346,14026296,24471275,6328086,449191,24624220,234256,484,22,1]),(11012362,[5042034,20974216,11026069,17036864,15929116,12352016,9646841,3707878,20926847,7542514,4760649,13086875,2836964,16591022,26612520,10648,22,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime3,prime3,prime5,prime7,prime13,prime107,by simp⟩
  · decide +kernel
theorem prime28433341 : Nat.Prime 28433341 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,5,13,29,419]) (top:=[28433340,28425800,28429571,15882790,10210928,19948732,13921031,21935863,11854398,451271,13584029,27077672,585302,5442006,3979927,10093316,13354397,4145834,15842551,20484364,8192,64,8,2,1])
    (ts:=[(28433340,[28425800,28429571,15882790,10210928,19948732,13921031,21935863,11854398,451271,13584029,27077672,585302,5442006,3979927,10093316,13354397,4145834,15842551,20484364,8192,64,8,2,1]),(15604908,[15604909,19446170,17529310,26097142,22771397,4293604,14358092,18253133,7154346,24216003,16192385,14760173,23462055,8443541,15568010,17767675,27469543,24524880,262144,512,16,4,2,1]),(26845223,[6296683,22997838,16011703,5593785,11320777,8032111,23682555,22580415,25850139,21349570,22186335,19043862,17406941,19192116,19921046,18071164,11517130,2097152,1024,32,4,2,1]),(25947716,[22100093,27651623,10972479,25859491,15163136,22682795,7317597,11797379,16711864,7919652,18838422,804281,16116694,17460194,6204734,3065610,65536,256,16,4,2,1]),(11972632,[18978099,18497704,18103248,12703656,4743683,1364625,11600124,21737217,21119094,22049414,28202299,25403407,17532414,23594835,25070774,16384,128,8,2,1]),(15600221,[16895142,5589358,23258871,19285959,26444776,11253949,10763038,8058347,8730097,6204734,3065610,65536,256,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime5,prime13,prime29,prime419,by simp⟩
  · decide +kernel
theorem prime28796461 : Nat.Prime 28796461 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,7,11,23,271]) (top:=[28796460,28788872,3794,12511801,3945727,20184916,15501588,1596953,23237416,6634532,6949258,11268481,22513868,22706719,14274907,5271309,17526302,6789516,9847964,19031884,8192,64,8,2,1])
    (ts:=[(28796460,[28788872,3794,12511801,3945727,20184916,15501588,1596953,23237416,6634532,6949258,11268481,22513868,22706719,14274907,5271309,17526302,6789516,9847964,19031884,8192,64,8,2,1]),(20183696,[20183697,5692885,1456145,25546986,16178754,9223054,22356046,6376022,14303086,11900870,21256093,16974274,4898696,2468707,12698364,304528,21485254,11120790,262144,512,16,4,2,1]),(15486590,[18433466,20353352,12517141,10583518,14202791,23535541,14426149,5512006,8133378,5102716,2933839,14721648,25330221,2530843,1000965,6462272,12434531,2097152,1024,32,4,2,1]),(14619840,[20114193,6780033,8487547,15645560,14085258,16169433,27413942,18646221,358528,6546763,7897611,11113278,15210956,15137521,23601665,15786677,16545534,32768,128,8,2,1]),(23227347,[20971354,25474651,23182373,22724946,14158483,25918526,352047,12940883,8612573,5614395,23196956,8702227,10031574,18197730,21622589,2576937,524288,512,16,4,2,1]),(7962357,[6332654,18645466,2314759,18838309,25656963,5264923,20364542,17443163,19657273,5833858,6132577,12180756,19489792,27899727,15686699,524288,512,16,4,2,1]),(23560207,[5891965,22734671,9253750,1259309,19493318,19756806,16884343,6232271,15597675,1905865,15629226,4757971,4096,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime7,prime11,prime23,prime271,by simp⟩
  · decide +kernel
theorem prime29498881 : Nat.Prime 29498881 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,2,2,2,2,2,2,3,5,23,167]) (top:=[29498880,7681,27143311,18192963,28766611,24414645,19186234,26169756,5776985,4482828,27698575,20015520,11904118,23804005,4551444,17955540,11633941,28050227,18064734,3658812,14299778,823543,343,7,1])
    (ts:=[(29498880,[7681,27143311,18192963,28766611,24414645,19186234,26169756,5776985,4482828,27698575,20015520,11904118,23804005,4551444,17955540,11633941,28050227,18064734,3658812,14299778,823543,343,7,1]),(17426055,[17426056,16393523,19496677,10240033,17720854,22675862,16082476,16189672,1384590,5080256,14188769,29449678,25745555,19638058,21753091,19270647,18737921,25794377,26568375,10854726,2401,49,7,1]),(26535914,[22444881,15310259,23978944,20352721,8034577,18092774,2049227,11368826,2954732,10340169,5543876,20832105,20511665,12821464,28108032,12604727,16035127,14087653,901716,16807,49,7,1]),(4203438,[29035909,28425793,7855919,14845609,29495028,17022830,27789737,26240720,4092816,6678708,21751700,12559298,6350767,25849726,24971471,8985339,10854726,2401,49,7,1]),(11443125,[3658670,14452633,18016836,25866943,7716630,8575874,10738728,22203321,17096360,15677372,2609899,14775679,27297277,16985320,16807,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime2,prime3,prime5,prime23,prime167,by simp⟩
  · decide +kernel
theorem prime29961541 : Nat.Prime 29961541 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,3,5,7,7,43,79]) (top:=[29961540,29953800,16596503,13548698,4419655,20852528,20953593,24465857,10951379,11324147,27989209,16084769,26987382,19947961,17139836,14274644,12190089,28442722,7552858,28174800,14734381,279936,216,6,1])
    (ts:=[(29961540,[29953800,16596503,13548698,4419655,20852528,20953593,24465857,10951379,11324147,27989209,16084769,26987382,19947961,17139836,14274644,12190089,28442722,7552858,28174800,14734381,279936,216,6,1]),(17710429,[17710430,22380814,14203663,23473230,2084269,29617269,14486742,9527293,4239031,20517048,14706136,28069975,22144047,7443960,17319509,4672707,2436523,26073254,1613872,10077696,1296,36,6,1]),(10253334,[23263383,2756784,2812232,1052208,22676425,7338864,15490834,14700392,2108309,3491874,29100287,50858,20189892,22260512,7791569,4318310,1313357,19019401,3258564,7776,36,6,1]),(13607224,[6754262,26698169,24228675,22758536,14151868,24103725,7550376,10693328,6377012,16509005,25008773,7355126,23765137,9920912,20687237,4913882,21383862,21091519,1679616,1296,36,6,1]),(2563811,[15410181,13394557,1520352,7513166,9754433,1014386,17225066,18917931,10317697,15918496,19578396,1815175,6587573,24280477,28137851,543094,7776,36,6,1]),(6088695,[2119686,12428650,23840648,4471417,1160348,12548532,20190082,13641377,27302554,9918955,5132608,25909860,7880142,24231783,3258564,7776,36,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime5,prime7,prime7,prime43,prime79,by simp⟩
  · decide +kernel
theorem prime30646621 : Nat.Prime 30646621 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,3,5,19,29,103]) (top:=[30646620,30638792,30642707,3323399,7173303,4820278,21702438,30498934,10936608,11200141,29250638,16577640,294059,26249672,9470736,23309254,21638239,20365509,6901033,15878355,16384,128,8,2,1])
    (ts:=[(30646620,[30638792,30642707,3323399,7173303,4820278,21702438,30498934,10936608,11200141,29250638,16577640,294059,26249672,9470736,23309254,21638239,20365509,6901033,15878355,16384,128,8,2,1]),(28180355,[28180356,29621337,28904761,25200495,18721449,7554865,8981857,14022064,13907130,6558561,21540568,6956219,28623902,12429244,11147350,24433812,19360865,8363195,524288,512,16,4,2,1]),(2948463,[1258414,6051726,7483693,5476509,6085939,24897646,14867475,18862235,14436819,20742647,27489350,29504554,9356148,19816739,23812324,2245998,26361071,8388608,2048,32,4,2,1]),(17232886,[2534853,10962226,22158858,2136641,18719801,19469596,30149198,13183996,20087293,7181623,645658,14238517,25201351,10578694,27008842,16777216,4096,64,8,2,1]),(12316642,[9691996,23896433,5064092,28051865,21797191,26479082,445217,12326172,6102866,23054664,14381322,6035391,24691625,12613418,4440356,65536,256,16,4,2,1]),(8555578,[29766663,25896237,29504661,21920736,4844338,25559945,19063554,19423113,520014,9792915,18100579,11139803,9752454,262144,512,16,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime3,prime5,prime19,prime29,prime103,by simp⟩
  · decide +kernel
theorem prime32072041 : Nat.Prime 32072041 := by
  apply lucas_by_trace (a:=31) (fs:=[2,2,2,3,3,5,7,11,13,89]) (top:=[32072040,8009,2182706,22855575,9892063,10961091,14202608,22275424,10087230,24268440,13593584,2726076,15646766,15529213,16322370,2655509,929658,12302442,23998414,25540903,27855115,26874974,29791,31,1])
    (ts:=[(32072040,[8009,2182706,22855575,9892063,10961091,14202608,22275424,10087230,24268440,13593584,2726076,15646766,15529213,16322370,2655509,929658,12302442,23998414,25540903,27855115,26874974,29791,31,1]),(9800357,[9800358,21297155,17313775,10715581,2767674,577754,11716312,30481802,21892487,4950115,20038900,13539120,19935880,22161160,13321980,25888332,1520060,22790273,8764219,17990951,28629151,961,31,1]),(30026163,[29499874,151105,4538422,5021987,2861406,1749587,6679077,2632539,26467111,9115132,27058518,1826437,10522380,26211224,7988614,21334201,11007930,15524052,2473812,21558574,29791,31,1]),(30487919,[20288657,20642915,14582151,6486316,23731945,3230243,25416508,25738049,13658319,5669587,23527055,26934933,7287567,23698041,17185294,20317588,17365808,20683321,31323169,923521,961,31,1]),(12804990,[23781727,31397696,9842657,9046023,24123452,25221663,5934455,10296949,20938490,19843948,1677999,11343740,26025548,17787229,3186936,18804983,19539717,12494784,28629151,961,31,1]),(29342068,[4531314,24561804,26650694,14282762,24032835,14225579,22602086,26789270,11118624,13877728,23248833,10125270,29696415,20574125,1193269,22764798,31814172,8857009,923521,961,31,1]),(876731,[13669166,29666170,2045472,3842651,28107990,12860012,11226082,17758495,25568640,29404125,3722980,12517788,11987014,15114461,17990951,28629151,961,31,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime3,prime5,prime7,prime11,prime13,prime89,by simp⟩
  · decide +kernel
theorem prime32554381 : Nat.Prime 32554381 := by
  apply lucas_by_trace (a:=6) (fs:=[2,2,3,5,269,2017]) (top:=[32554380,32546312,1557587,12335092,20161740,11791901,8190787,13295566,8050811,8146784,20852228,4758264,26245122,24352136,4495055,20491030,20479652,12269992,29423711,31569667,2059793,279936,216,6,1])
    (ts:=[(32554380,[32546312,1557587,12335092,20161740,11791901,8190787,13295566,8050811,8146784,20852228,4758264,26245122,24352136,4495055,20491030,20479652,12269992,29423711,31569667,2059793,279936,216,6,1]),(15345915,[15345916,21877192,17364392,27327523,31915990,12002386,28680440,874953,17351645,28174480,8800617,7651904,8357131,11559942,26097027,30240043,14198125,7706574,194916,27911795,7776,36,6,1]),(16835216,[4497429,31168812,3871351,24840719,12764248,8370374,4040508,8420343,20747048,26365764,8341617,29027127,20921294,22277326,22691182,5698473,7348650,24730469,28193190,46656,216,6,1]),(19871769,[7229544,4431715,17566819,15676113,30315720,11029978,2413989,24317320,32306941,16383512,23798433,5398377,5769029,279936,216,6,1]),(399940,[8837224,32528066,25893687,26214643,16826803,9808477,18512759,13770361,31569667,2059793,279936,216,6,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime269,prime2017,by simp⟩
  · decide +kernel
theorem prime32715961 : Nat.Prime 32715961 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,5,337,809]) (top:=[32715960,32707872,764357,15884906,9980889,19850389,2951696,11892773,31699071,960021,30352966,22846965,31780751,2158750,21786032,26886343,2111552,698778,24981409,25981382,17545389,823543,343,7,1])
    (ts:=[(32715960,[32707872,764357,15884906,9980889,19850389,2951696,11892773,31699071,960021,30352966,22846965,31780751,2158750,21786032,26886343,2111552,698778,24981409,25981382,17545389,823543,343,7,1]),(17390948,[17390949,29462033,2425951,8165838,17384240,18664649,21268047,10040448,18452458,32352730,27637752,14755163,17146351,15059826,23276079,19975057,21714523,18483666,16396430,20747561,16807,49,7,1]),(30318022,[20196427,9379569,21201372,28910803,15448908,1609665,3662404,18238724,3562895,5742233,32101356,21236376,32475928,22679065,11014735,12679479,14469984,10527347,2435698,117649,343,7,1]),(2991510,[8361276,23459359,24568184,24514851,6620236,28437071,14113038,23090956,23072441,3374156,20325486,29546159,14369083,16807,49,7,1]),(4327202,[29227575,23626986,28972341,31036207,20889015,31473620,22711750,17384570,22359567,32425506,21037182,7637646,2401,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime337,prime809,by simp⟩
  · decide +kernel
theorem prime827 : Nat.Prime 827 := by
  apply lucas_by_trace (a:=2) (fs:=[2,7,59]) (top:=[826,61,683,95,561,788,64,8,2,1])
    (ts:=[(826,[61,683,95,561,788,64,8,2,1]),(270,[337,706,671,128,8,2,1]),(671,[128,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime7,prime59,by simp⟩
  · decide +kernel
theorem prime34188181 : Nat.Prime 34188181 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,3,5,13,53,827]) (top:=[34188180,34179912,6343182,19535851,6017341,4004208,11929872,6507812,13443223,1259476,30064743,4377830,19238357,31897774,26973975,19739656,27090710,32388730,17509693,9617012,1534922,5764801,2401,49,7,1])
    (ts:=[(34188180,[34179912,6343182,19535851,6017341,4004208,11929872,6507812,13443223,1259476,30064743,4377830,19238357,31897774,26973975,19739656,27090710,32388730,17509693,9617012,1534922,5764801,2401,49,7,1]),(32029821,[32029822,32939823,9025825,23547405,791713,18197069,18976034,13488895,2015424,8580652,31033949,24353178,15642958,4237394,11348994,22438981,11729988,23018636,19545580,8969801,16807,49,7,1]),(23304308,[18880213,30831066,21145130,3438411,22805469,11237709,8806410,23986107,22466084,23356055,5586719,6033045,19779612,3004559,22866581,33759959,10519863,22520012,33893634,117649,343,7,1]),(27209330,[25483145,33998557,24601596,18559034,24840475,18887307,28363864,32254749,18673201,25117379,31205428,28770522,7381070,20180964,24441733,24885935,27212355,8969801,16807,49,7,1]),(711684,[5252921,30660199,9837809,6828340,15705176,7110870,17446657,5661357,33277984,10470727,30573648,21588420,30500684,23091237,13655531,6165426,2401,49,7,1]),(19582803,[4478099,5986508,5313167,23309258,29639152,22092918,17479309,4514024,24441733,24885935,27212355,8969801,16807,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime13,prime53,prime827,by simp⟩
  · decide +kernel
theorem prime34686121 : Nat.Prime 34686121 := by
  apply lucas_by_trace (a:=13) (fs:=[2,2,2,3,5,7,7,17,347]) (top:=[34686120,8329,729917,33344069,441239,11027591,10417329,8298600,26137539,33478118,361000,20152208,32573758,4588436,31528690,20743023,3090693,18179645,26256425,13711903,29081819,17949938,28561,169,13,1])
    (ts:=[(34686120,[8329,729917,33344069,441239,11027591,10417329,8298600,26137539,33478118,361000,20152208,32573758,4588436,31528690,20743023,3090693,18179645,26256425,13711903,29081819,17949938,28561,169,13,1]),(4258241,[4258242,17012494,33171359,27818061,32910782,14809935,31088391,7229579,28707482,22013911,1911017,32688195,28990577,11354331,2328812,19093026,16040766,24810056,12654799,32580330,371293,169,13,1]),(32034974,[27249665,10777457,27943531,23451931,10490728,19797464,14624265,20346598,1807485,13389324,24825490,10954091,34075476,15611898,32718022,11316743,9298097,4333419,25668652,4826809,2197,13,1]),(3850865,[10389599,20045186,4808476,25727561,31078938,8737234,7978474,24276953,12045594,5687211,15123590,149516,25075010,15800812,32979911,23195867,19355493,24084350,25232468,28561,169,13,1]),(24866340,[34026479,21019926,26348799,26076297,11791846,34451095,15775833,10160396,29447371,33658470,15001506,12344284,21938890,5962446,11857668,17732061,2237063,28062396,2197,13,1]),(19660233,[30853751,4728004,18204989,32418279,12687254,15372394,31318685,22603390,19223487,548250,31929628,22807650,7310838,4826809,2197,13,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime7,prime7,prime17,prime347,by simp⟩
  · decide +kernel
theorem prime38377561 : Nat.Prime 38377561 := by
  apply lucas_by_trace (a:=17) (fs:=[2,2,2,3,5,13,73,337]) (top:=[38377560,8761,25788324,5219447,27280895,11885616,13752004,32826099,15891139,34654072,17882111,4944816,18743781,30874657,32503561,12257691,1686228,37991826,5896716,21219845,28670870,1213007,83521,289,17,1])
    (ts:=[(38377560,[8761,25788324,5219447,27280895,11885616,13752004,32826099,15891139,34654072,17882111,4944816,18743781,30874657,32503561,12257691,1686228,37991826,5896716,21219845,28670870,1213007,83521,289,17,1]),(33500425,[33500426,14363103,11809013,12473500,33732643,13066759,5887325,12659418,26895893,28874190,36058503,17142771,9024031,16667187,36360490,27006134,11262765,2559569,7192285,10981436,24137569,4913,17,1]),(1797513,[9197738,31942646,34743283,35821062,20106237,8209207,17280743,32110578,6138279,20529735,21685509,33207094,24246324,15758500,526441,35538348,18386118,15864072,26675002,26563063,4913,17,1]),(12304342,[7585193,18084626,32241034,231886,25596139,33143924,14933481,15036794,33604466,18732755,13089659,37729640,14642787,5863899,11239619,28738776,13437114,5160974,1419857,289,17,1]),(9029845,[36352545,29990259,36679217,13794532,27573290,30301174,4161534,21225509,37851507,28269155,18932632,23979753,33718753,33736906,33563378,29418900,83521,289,17,1]),(16529485,[2277990,4098215,7767804,37481275,3228464,14215154,31749311,35822451,32815468,32786667,36889320,28340085,33174168,24137569,4913,17,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime13,prime73,prime337,by simp⟩
  · decide +kernel
theorem prime39970741 : Nat.Prime 39970741 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,3,5,17,149,263]) (top:=[39970740,39961800,27160360,5504163,21104037,15772092,14632684,20989408,35554109,18923501,24923922,4736653,10096268,32486272,39010486,17624405,26115792,28617224,1823402,12087007,15725481,382866,2401,49,7,1])
    (ts:=[(39970740,[39961800,27160360,5504163,21104037,15772092,14632684,20989408,35554109,18923501,24923922,4736653,10096268,32486272,39010486,17624405,26115792,28617224,1823402,12087007,15725481,382866,2401,49,7,1]),(5224662,[5224663,27877454,35303207,12241131,36985116,5295730,35229253,7504988,1736410,3335928,19089252,2172866,14956786,17061502,31631655,27810858,15901432,1564256,1396243,11410815,117649,343,7,1]),(11777776,[3536300,1640973,1933270,26057117,8338794,12253531,18954117,13511510,4924441,10807725,15183119,37832140,4870390,1131293,12318051,21277660,11864828,3831134,36747668,823543,343,7,1]),(39711414,[18432179,37178124,5565486,1698674,15730098,31016362,17981467,477212,31260736,13129652,15799084,13208701,22172908,2362619,20310106,36976128,1952387,5764801,2401,49,7,1]),(23112857,[5742157,28212520,17928733,15448464,28227289,24369886,14096537,23880735,27650814,10379258,15879609,38108088,27842602,17409230,5764801,2401,49,7,1]),(18212287,[38629316,31442365,25812673,7783375,13239001,6989792,23944757,24807351,26796302,17591720,11457424,13146927,13666709,382866,2401,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime17,prime149,prime263,by simp⟩
  · decide +kernel
theorem prime40221481 : Nat.Prime 40221481 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,5,13,19,23,59]) (top:=[40221480,8969,19746018,35321612,35059146,2207017,9531408,13616929,40046917,2405225,33605875,10945314,36214253,31051522,38136890,19004831,25350902,8438334,38392846,4094837,8099854,132126,2401,49,7,1])
    (ts:=[(40221480,[8969,19746018,35321612,35059146,2207017,9531408,13616929,40046917,2405225,33605875,10945314,36214253,31051522,38136890,19004831,25350902,8438334,38392846,4094837,8099854,132126,2401,49,7,1]),(24270900,[24270901,33174553,13706981,26190573,28148658,10169970,12586876,1194346,35487642,22905786,25724793,36813210,1935093,10053261,31445920,16554124,23971052,35376259,12395394,5097737,117649,343,7,1]),(18680147,[22046837,33794604,7358180,9949028,14884289,34610845,32443543,675563,17230300,9097784,30444982,37711705,893768,7345261,28380663,30143606,17691811,22336859,19000108,823543,343,7,1]),(4648098,[232340,4104452,19854664,3743484,12353353,9987398,14151370,21299845,38782731,27434796,32153875,28354008,12334403,37441318,17883978,15292531,20774131,6474174,16807,49,7,1]),(30014150,[7201640,12691728,24640239,9800637,3789071,9173965,16645725,28351323,36456065,17355504,32063874,18863440,2092532,18528782,35069023,8526104,12336313,5764801,2401,49,7,1]),(39772046,[20453166,960364,35099907,2511957,20081499,31674251,8062265,35611798,27846346,32840235,2639975,17357889,26272325,37778022,3913008,6324796,35684159,117649,343,7,1]),(18263809,[12137956,32642370,11834348,7035991,5239787,22257306,9666650,3096131,29642474,16726351,9714263,32806048,13137797,36998737,16477497,924882,16807,49,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime13,prime19,prime23,prime59,by simp⟩
  · decide +kernel
theorem prime40869841 : Nat.Prime 40869841 := by
  apply lucas_by_trace (a:=14) (fs:=[2,2,2,2,3,5,11,113,137]) (top:=[40869840,40860800,25920585,31762128,12586796,35414838,33798657,4593107,7433670,34276944,14677880,21127082,29500376,28676428,12587606,17396888,28251961,25603723,24466270,18148976,1536444,21777079,38416,196,14,1])
    (ts:=[(40869840,[40860800,25920585,31762128,12586796,35414838,33798657,4593107,7433670,34276944,14677880,21127082,29500376,28676428,12587606,17396888,28251961,25603723,24466270,18148976,1536444,21777079,38416,196,14,1]),(31892371,[31892372,2197956,33399838,9212284,977937,33541975,12989364,15434025,6703781,32957340,29026452,6492414,10205496,22971920,12845390,24268788,32864010,13984693,11476842,4597234,7529536,2744,14,1]),(36991292,[15845381,17322914,13626151,3452729,25612102,13549349,1916397,1021343,26402871,25510256,8118359,5959033,12459181,35261988,4231989,33972689,25538219,21455230,26899068,23673822,2744,14,1]),(19174907,[11330257,12475642,21108416,4448473,8443720,8800278,992374,25068679,22414977,10955261,25432065,15111906,28651938,34273522,22535033,26688802,22676878,1921362,23673822,2744,14,1]),(27612102,[31485521,12407943,38690432,27982724,26498845,26102286,29409299,11256870,18621839,21103640,36335009,24392639,27781193,6408713,17844020,537824,196,14,1]),(34534492,[17096813,3889792,32631964,27760332,3882341,14413447,25705271,30216923,23596818,1061761,18209337,26330812,28451262,109746,21777079,38416,196,14,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime3,prime5,prime11,prime113,prime137,by simp⟩
  · decide +kernel
theorem prime40942201 : Nat.Prime 40942201 := by
  apply lucas_by_trace (a:=7) (fs:=[2,2,2,3,5,5,13,29,181]) (top:=[40942200,40933152,20710963,32821632,23283600,12720932,39841844,28146491,10858873,37473437,16505789,39581057,40590810,17590237,20610361,36327409,13359795,22528585,10267933,39819555,11828220,40353607,2401,49,7,1])
    (ts:=[(40942200,[40933152,20710963,32821632,23283600,12720932,39841844,28146491,10858873,37473437,16505789,39581057,40590810,17590237,20610361,36327409,13359795,22528585,10267933,39819555,11828220,40353607,2401,49,7,1]),(4414349,[4414350,26798126,1933086,12004719,16444613,6976355,38928629,21727775,3018364,36171503,24371996,40111421,37798659,16976752,30698874,10930096,17793097,27151217,38379339,19762841,117649,343,7,1]),(37723657,[20088992,16486042,27034323,31163325,35027277,10833244,20075704,21692996,38436849,24456108,34525402,14804009,24009796,11552584,28801017,9021345,13530637,38116019,26708586,823543,343,7,1]),(8556330,[33506876,36067801,26078459,36657023,270238,19616886,18573197,6687341,4830421,40175591,25093601,22884356,20454404,27958848,31530265,16517785,22507685,2823263,117649,343,7,1]),(17137232,[17196921,38986911,27773218,34531795,16680801,28062132,27052761,6894065,26157198,7024623,33970473,10145424,16494240,34850774,6712220,6391966,36822043,16807,49,7,1]),(35416706,[7856137,25378527,33738067,13749995,8271348,33153274,915869,31932356,31009611,30249739,6274024,18987804,23002167,19762841,117649,343,7,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime5,prime13,prime29,prime181,by simp⟩
  · decide +kernel
theorem prime911 : Nat.Prime 911 := by
  apply lucas_by_trace (a:=17) (fs:=[2,5,7,13]) (top:=[910,526,716,259,793,211,587,358,17,1])
    (ts:=[(910,[526,716,259,793,211,587,358,17,1]),(19,[429,651,248,451,519,289,17,1]),(49,[7,631,853,869,620,289,17,1]),(900,[881,836,869,620,289,17,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime5,prime7,prime13,by simp⟩
  · decide +kernel
theorem prime41486941 : Nat.Prime 41486941 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,3,5,11,23,911]) (top:=[41486940,41477832,41482387,34186596,40591697,19190777,12009210,9581307,8209906,494372,34223026,1284198,26949960,38036868,22618024,20462432,31615934,15255451,6016763,12358697,524288,512,16,4,2,1])
    (ts:=[(41486940,[41477832,41482387,34186596,40591697,19190777,12009210,9581307,8209906,494372,34223026,1284198,26949960,38036868,22618024,20462432,31615934,15255451,6016763,12358697,524288,512,16,4,2,1]),(20418868,[20418869,9512109,35713514,38782543,40251874,31489274,5883876,10771155,31986091,18685339,16823484,12951410,35418657,3990703,2266852,40362209,4641936,14309784,25621923,8192,64,8,2,1]),(34802864,[24436988,30876896,9466290,19967002,39611864,27844705,12509441,6293606,16704205,19244923,23277498,33019734,18548838,20670117,28137473,17634504,16657286,31649657,32768,128,8,2,1]),(17905374,[6037197,26335352,12264289,18239021,5200867,30656378,10379758,19343847,40204504,18721578,22267677,11336786,17746682,11888558,23831190,1556737,19513810,16384,128,8,2,1]),(22293483,[6470079,41340465,21038583,11684290,9104240,1594221,4834876,10178190,39357000,19220772,11159046,24194745,4954390,24081129,31504390,9756905,8192,64,8,2,1]),(23458673,[37153739,24344114,1423852,25510034,11971797,22461657,21768972,24025439,10549022,22095835,4194304,2048,32,4,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime3,prime5,prime11,prime23,prime911,by simp⟩
  · decide +kernel
theorem prime4621 : Nat.Prime 4621 := by
  apply lucas_by_trace (a:=2) (fs:=[2,2,3,5,7,11]) (top:=[4620,4469,2386,981,2618,3765,3490,3368,512,16,4,2,1])
    (ts:=[(4620,[4469,2386,981,2618,3765,3490,3368,512,16,4,2,1]),(2857,[2858,4511,3171,4018,2287,2986,4096,64,8,2,1]),(1153,[228,581,51,1831,1566,2521,128,8,2,1]),(1159,[2203,4448,1446,776,4230,1024,32,4,2,1]),(2132,[797,871,4245,2702,3571,64,8,2,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime3,prime5,prime7,prime11,by simp⟩
  · decide +kernel
theorem prime42698041 : Nat.Prime 42698041 := by
  apply lucas_by_trace (a:=43) (fs:=[2,2,2,3,5,7,11,4621]) (top:=[42698040,9241,33941590,11117987,21464001,41279914,39452075,22624114,31108965,14147690,16699793,12109292,31778963,29643208,1517575,34479912,39695525,29039478,10858664,27198723,32390952,29516201,18914320,1849,43,1])
    (ts:=[(42698040,[9241,33941590,11117987,21464001,41279914,39452075,22624114,31108965,14147690,16699793,12109292,31778963,29643208,1517575,34479912,39695525,29039478,10858664,27198723,32390952,29516201,18914320,1849,43,1]),(12298217,[12298218,14361845,9909447,8781186,31378751,9448300,19686779,42339813,9064373,28175041,11615680,381964,22048298,9670463,5315468,7169754,16552341,19705010,23060736,17561506,2052981,79507,43,1]),(23940475,[30466352,35271376,24301958,11948038,30343319,11941737,29989359,8640329,17911989,36597625,18101017,34265582,11820252,17047990,25618298,29215763,20762820,17033587,36716842,38534261,3418801,1849,43,1]),(11306378,[21873748,18612040,20495373,12940510,36784067,7946760,34423975,20651155,23677234,36861007,35663112,38208732,23574336,5350230,41073173,29871032,13029431,17775790,30953454,18914320,1849,43,1]),(12967124,[32875731,41838435,40948317,10398167,41427391,42300893,33150375,13066525,3896045,21022810,37491168,38952435,39659734,14901417,9269758,20054382,26655946,29278061,2882101,79507,43,1]),(33942429,[24833368,13101629,4070906,5160589,5807985,19827965,8388058,37882681,42253709,34447665,3418801,1849,43,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime3,prime5,prime7,prime11,prime4621,by simp⟩
  · decide +kernel
theorem prime81523681 : Nat.Prime 81523681 := by
  apply lucas_by_trace (a:=22) (fs:=[2,2,2,2,2,3,5,7,19,1277]) (top:=[81523680,12769,113,51498699,80731250,31556479,36855910,14383899,13643352,37477554,74939980,73307641,62438031,26917285,34553791,51470104,50853435,50503587,2313932,72174846,32739714,25720206,66549544,234256,484,22,1])
    (ts:=[(81523680,[12769,113,51498699,80731250,31556479,36855910,14383899,13643352,37477554,74939980,73307641,62438031,26917285,34553791,51470104,50853435,50503587,2313932,72174846,32739714,25720206,66549544,234256,484,22,1]),(11881048,[11881049,6468429,77300132,25720985,27367599,67876079,29308460,50564754,14410855,81400223,20099980,2333991,42337177,23984931,39318335,45982675,66244980,48433577,66897179,79567022,15709260,31856223,10648,22,1]),(49028037,[35071178,1515332,25302857,70874751,19618250,80624370,41544178,59249833,3477399,59225179,52967642,42768761,52268388,42992013,75936779,49067488,30184842,1692612,18198428,67130749,48647458,10648,22,1]),(75186877,[31257354,14533095,67038633,57182174,47568382,7708991,19138412,28413417,59931441,43376712,61532999,1258176,34730319,9271015,7144995,72543358,37107845,37061080,30709009,8125301,5153632,484,22,1]),(72545144,[18464667,70486366,74204967,18740912,36264954,45932996,74979593,22082683,75609185,63608269,20428989,71990850,76345576,5972930,61153207,6199075,74270692,9450220,10436223,234256,484,22,1]),(52849799,[70358077,23338597,17425216,34172947,22798758,19595637,40135518,19676883,30184842,1692612,18198428,67130749,48647458,10648,22,1])])
  · simp only [List.forall_mem_cons]
    exact ⟨prime2,prime2,prime2,prime2,prime2,prime3,prime5,prime7,prime19,prime1277,by simp⟩
  · decide +kernel

def primes0 : List ℕ := [2,5,13,17,29,37,41,53,61,73,89,97,101,109,113,137,149,157,173,181]
private theorem primes0_ok : ∀ q ∈ primes0, q.Prime := by
  simp only [primes0, List.forall_mem_cons]
  exact ⟨prime2,prime5,prime13,prime17,prime29,prime37,prime41,prime53,prime61,prime73,prime89,prime97,prime101,prime109,prime113,prime137,prime149,prime157,prime173,prime181,by simp⟩

def primes1 : List ℕ := [193,197,229,233,241,257,269,277,281,293,313,317,337,349,353,373,389,401,409,421]
private theorem primes1_ok : ∀ q ∈ primes1, q.Prime := by
  simp only [primes1, List.forall_mem_cons]
  exact ⟨prime193,prime197,prime229,prime233,prime241,prime257,prime269,prime277,prime281,prime293,prime313,prime317,prime337,prime349,prime353,prime373,prime389,prime401,prime409,prime421,by simp⟩

def primes2 : List ℕ := [457,461,509,521,541,557,569,577,593,601,613,641,653,661,673,709,733,757,761,769]
private theorem primes2_ok : ∀ q ∈ primes2, q.Prime := by
  simp only [primes2, List.forall_mem_cons]
  exact ⟨prime457,prime461,prime509,prime521,prime541,prime557,prime569,prime577,prime593,prime601,prime613,prime641,prime653,prime661,prime673,prime709,prime733,prime757,prime761,prime769,by simp⟩

def primes3 : List ℕ := [773,797,809,857,881,929,937,941,953,977,997,1009,1021,1049,1061,1069,1093,1097,1109,1181]
private theorem primes3_ok : ∀ q ∈ primes3, q.Prime := by
  simp only [primes3, List.forall_mem_cons]
  exact ⟨prime773,prime797,prime809,prime857,prime881,prime929,prime937,prime941,prime953,prime977,prime997,prime1009,prime1021,prime1049,prime1061,prime1069,prime1093,prime1097,prime1109,prime1181,by simp⟩

def primes4 : List ℕ := [1213,1217,1229,1249,1277,1297,1321,1361,1409,1429,1453,1481,1493,1601,1637,1669,1693,1721,1733,1741]
private theorem primes4_ok : ∀ q ∈ primes4, q.Prime := by
  simp only [primes4, List.forall_mem_cons]
  exact ⟨prime1213,prime1217,prime1229,prime1249,prime1277,prime1297,prime1321,prime1361,prime1409,prime1429,prime1453,prime1481,prime1493,prime1601,prime1637,prime1669,prime1693,prime1721,prime1733,prime1741,by simp⟩

def primes5 : List ℕ := [1789,1861,1877,1913,2017,2089,2237,2269,2273,2281,2297,2309,2333,2477,2609,2633,2677,2689,2749,2777]
private theorem primes5_ok : ∀ q ∈ primes5, q.Prime := by
  simp only [primes5, List.forall_mem_cons]
  exact ⟨prime1789,prime1861,prime1877,prime1913,prime2017,prime2089,prime2237,prime2269,prime2273,prime2281,prime2297,prime2309,prime2333,prime2477,prime2609,prime2633,prime2677,prime2689,prime2749,prime2777,by simp⟩

def primes6 : List ℕ := [2957,3001,3037,3049,3253,3301,3361,3373,3389,3457,3541,3581,3701,3709,3733,3793,3917,4049,4133,4289]
private theorem primes6_ok : ∀ q ∈ primes6, q.Prime := by
  simp only [primes6, List.forall_mem_cons]
  exact ⟨prime2957,prime3001,prime3037,prime3049,prime3253,prime3301,prime3361,prime3373,prime3389,prime3457,prime3541,prime3581,prime3701,prime3709,prime3733,prime3793,prime3917,prime4049,prime4133,prime4289,by simp⟩

def primes7 : List ℕ := [4297,4421,4561,4597,4657,4789,5101,5273,5573,5641,5717,5857,6029,6037,6053,6257,6277,6701,6793,6829]
private theorem primes7_ok : ∀ q ∈ primes7, q.Prime := by
  simp only [primes7, List.forall_mem_cons]
  exact ⟨prime4297,prime4421,prime4561,prime4597,prime4657,prime4789,prime5101,prime5273,prime5573,prime5641,prime5717,prime5857,prime6029,prime6037,prime6053,prime6257,prime6277,prime6701,prime6793,prime6829,by simp⟩

def primes8 : List ℕ := [7333,7537,7681,8117,8389,8501,8941,9277,9377,10181,10193,10301,10313,10357,10453,10529,10909,11117,11173,11257]
private theorem primes8_ok : ∀ q ∈ primes8, q.Prime := by
  simp only [primes8, List.forall_mem_cons]
  exact ⟨prime7333,prime7537,prime7681,prime8117,prime8389,prime8501,prime8941,prime9277,prime9377,prime10181,prime10193,prime10301,prime10313,prime10357,prime10453,prime10529,prime10909,prime11117,prime11173,prime11257,by simp⟩

def primes9 : List ℕ := [11393,12097,12281,13633,13781,14389,14437,14717,15013,15377,15937,16033,16057,16381,16993,17033,17189,17393,18749,20357]
private theorem primes9_ok : ∀ q ∈ primes9, q.Prime := by
  simp only [primes9, List.forall_mem_cons]
  exact ⟨prime11393,prime12097,prime12281,prime13633,prime13781,prime14389,prime14437,prime14717,prime15013,prime15377,prime15937,prime16033,prime16057,prime16381,prime16993,prime17033,prime17189,prime17393,prime18749,prime20357,by simp⟩

def primes10 : List ℕ := [22073,22109,22453,23197,23857,24329,25409,26017,26293,26669,26801,26921,30169,30661,34057,34261,36821,38069,39157,39733]
private theorem primes10_ok : ∀ q ∈ primes10, q.Prime := by
  simp only [primes10, List.forall_mem_cons]
  exact ⟨prime22073,prime22109,prime22453,prime23197,prime23857,prime24329,prime25409,prime26017,prime26293,prime26669,prime26801,prime26921,prime30169,prime30661,prime34057,prime34261,prime36821,prime38069,prime39157,prime39733,by simp⟩

def primes11 : List ℕ := [41641,41761,43717,44221,44621,44797,45293,48221,54401,54521,54833,55633,55901,56093,56333,56417,57193,59417,59957,60901]
private theorem primes11_ok : ∀ q ∈ primes11, q.Prime := by
  simp only [primes11, List.forall_mem_cons]
  exact ⟨prime41641,prime41761,prime43717,prime44221,prime44621,prime44797,prime45293,prime48221,prime54401,prime54521,prime54833,prime55633,prime55901,prime56093,prime56333,prime56417,prime57193,prime59417,prime59957,prime60901,by simp⟩

def primes12 : List ℕ := [62981,69821,71333,76421,76801,77933,82021,83389,83641,85049,86413,95093,100801,101333,106261,107137,109313,110569,111641,120977]
private theorem primes12_ok : ∀ q ∈ primes12, q.Prime := by
  simp only [primes12, List.forall_mem_cons]
  exact ⟨prime62981,prime69821,prime71333,prime76421,prime76801,prime77933,prime82021,prime83389,prime83641,prime85049,prime86413,prime95093,prime100801,prime101333,prime106261,prime107137,prime109313,prime110569,prime111641,prime120977,by simp⟩

def primes13 : List ℕ := [124769,129341,132749,135721,152717,160441,161881,165553,189977,205441,218461,220973,232073,248041,252869,262693,264289,302873,306457,324997]
private theorem primes13_ok : ∀ q ∈ primes13, q.Prime := by
  simp only [primes13, List.forall_mem_cons]
  exact ⟨prime124769,prime129341,prime132749,prime135721,prime152717,prime160441,prime161881,prime165553,prime189977,prime205441,prime218461,prime220973,prime232073,prime248041,prime252869,prime262693,prime264289,prime302873,prime306457,prime324997,by simp⟩

def primes14 : List ℕ := [337021,359153,366997,369013,373649,388081,400249,401017,403061,412109,423617,429413,431237,431521,437881,444833,477209,511417,571381,580417]
private theorem primes14_ok : ∀ q ∈ primes14, q.Prime := by
  simp only [primes14, List.forall_mem_cons]
  exact ⟨prime337021,prime359153,prime366997,prime369013,prime373649,prime388081,prime400249,prime401017,prime403061,prime412109,prime423617,prime429413,prime431237,prime431521,prime437881,prime444833,prime477209,prime511417,prime571381,prime580417,by simp⟩

def primes15 : List ℕ := [584609,590921,637321,655717,684473,684869,687901,697381,699197,710849,733813,734057,791933,802589,821801,845069,853873,926161,931169,989753]
private theorem primes15_ok : ∀ q ∈ primes15, q.Prime := by
  simp only [primes15, List.forall_mem_cons]
  exact ⟨prime584609,prime590921,prime637321,prime655717,prime684473,prime684869,prime687901,prime697381,prime699197,prime710849,prime733813,prime734057,prime791933,prime802589,prime821801,prime845069,prime853873,prime926161,prime931169,prime989753,by simp⟩

def primes16 : List ℕ := [994181,1000777,1082381,1108561,1178549,1181969,1192837,1244797,1248209,1330237,1420253,1460341,1469189,1515541,1534289,1537013,1708169,1726313,1768537,1806901]
private theorem primes16_ok : ∀ q ∈ primes16, q.Prime := by
  simp only [primes16, List.forall_mem_cons]
  exact ⟨prime994181,prime1000777,prime1082381,prime1108561,prime1178549,prime1181969,prime1192837,prime1244797,prime1248209,prime1330237,prime1420253,prime1460341,prime1469189,prime1515541,prime1534289,prime1537013,prime1708169,prime1726313,prime1768537,prime1806901,by simp⟩

def primes17 : List ℕ := [1814737,1836053,1899301,1954717,2334961,2511637,2574181,2601481,2740141,2834581,2853661,3116077,3248701,3403441,3723721,3889261,3990449,4503001,4648201,4832941]
private theorem primes17_ok : ∀ q ∈ primes17, q.Prime := by
  simp only [primes17, List.forall_mem_cons]
  exact ⟨prime1814737,prime1836053,prime1899301,prime1954717,prime2334961,prime2511637,prime2574181,prime2601481,prime2740141,prime2834581,prime2853661,prime3116077,prime3248701,prime3403441,prime3723721,prime3889261,prime3990449,prime4503001,prime4648201,prime4832941,by simp⟩

def primes18 : List ℕ := [5377289,5501189,5541121,5566657,6110549,6226921,6293249,6778229,6848701,6878341,6922921,7956061,8084221,8197201,8824201,8993041,9197761,9456901,10401361,11143921]
private theorem primes18_ok : ∀ q ∈ primes18, q.Prime := by
  simp only [primes18, List.forall_mem_cons]
  exact ⟨prime5377289,prime5501189,prime5541121,prime5566657,prime6110549,prime6226921,prime6293249,prime6778229,prime6848701,prime6878341,prime6922921,prime7956061,prime8084221,prime8197201,prime8824201,prime8993041,prime9197761,prime9456901,prime10401361,prime11143921,by simp⟩

def primes19 : List ℕ := [11524801,12545041,12605221,13944481,14802241,16068781,17105401,18174421,18611101,19350421,19851301,20028121,20231161,21654781,23317621,23399641,24985381,28042561,28433341,28796461]
private theorem primes19_ok : ∀ q ∈ primes19, q.Prime := by
  simp only [primes19, List.forall_mem_cons]
  exact ⟨prime11524801,prime12545041,prime12605221,prime13944481,prime14802241,prime16068781,prime17105401,prime18174421,prime18611101,prime19350421,prime19851301,prime20028121,prime20231161,prime21654781,prime23317621,prime23399641,prime24985381,prime28042561,prime28433341,prime28796461,by simp⟩

def primes20 : List ℕ := [29498881,29961541,30646621,31821313,32072041,32554381,32715961,34188181,34686121,38377561,39970741,40221481,40869841,40942201,41486941,42698041,81523681,128307953,103308219233,211279685857]
private theorem primes20_ok : ∀ q ∈ primes20, q.Prime := by
  simp only [primes20, List.forall_mem_cons]
  exact ⟨prime29498881,prime29961541,prime30646621,prime31821313,prime32072041,prime32554381,prime32715961,prime34188181,prime34686121,prime38377561,prime39970741,prime40221481,prime40869841,prime40942201,prime41486941,prime42698041,prime81523681,prime128307953,prime103308219233,prime211279685857,by simp⟩

def primes21 : List ℕ := [297693422977,230512752775793,1867014467578129,42140162533983233,1108161677126609953,59513723321784968513,1237774686436320725873,6889058352154370361793,984905291299292743650178797111957089]
private theorem primes21_ok : ∀ q ∈ primes21, q.Prime := by
  simp only [primes21, List.forall_mem_cons]
  exact ⟨prime297693422977,prime230512752775793,prime1867014467578129,prime42140162533983233,prime1108161677126609953,prime59513723321784968513,prime1237774686436320725873,prime6889058352154370361793,prime984905291299292743650178797111957089,by simp⟩

def primePool : List ℕ := primes0 ++ (primes1 ++ (primes2 ++ (primes3 ++ (primes4 ++ (primes5 ++ (primes6 ++ (primes7 ++ (primes8 ++ (primes9 ++ (primes10 ++ (primes11 ++ (primes12 ++ (primes13 ++ (primes14 ++ (primes15 ++ (primes16 ++ (primes17 ++ (primes18 ++ (primes19 ++ (primes20 ++ (primes21)))))))))))))))))))))

theorem primePool_sound : ∀ q ∈ primePool, q.Prime := by
  simp only [primePool, List.forall_mem_append]
  exact ⟨primes0_ok,primes1_ok,primes2_ok,primes3_ok,primes4_ok,primes5_ok,primes6_ok,primes7_ok,primes8_ok,primes9_ok,primes10_ok,primes11_ok,primes12_ok,primes13_ok,primes14_ok,primes15_ok,primes16_ok,primes17_ok,primes18_ok,primes19_ok,primes20_ok,primes21_ok⟩

end Erdos1052.Fifth73.Cert
