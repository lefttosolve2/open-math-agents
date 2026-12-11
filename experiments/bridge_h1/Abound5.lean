import Row6Main
import Row6CompactCut0322

namespace Row6

theorem abound_5_2 : P2.ABound 5 2 43 :=
  abound_of_run (by norm_num) (by norm_num) (by norm_num)
    Row6GeneratedCut.cut_322 Row6GeneratedCut.full_run_ok

#print axioms abound_5_2

end Row6
