import A24InitialInventoryCore
import A24LowPrimes

namespace Erdos1052.Fifth73.Search

theorem first_inventory {n : ℕ} (c : Case n) :
    Inventory n (profileData (actualProfile n)) (initial (actualProfile n)) (firstRemaining n) :=
  first_inventory_of_rows c Cert.low_row_primes

end Erdos1052.Fifth73.Search
