import Mathlib.Data.Nat.Basic
namespace OMA.FamilyProfiles
def primeList : List ℕ := [10589741,15790321,21523361,22366891,25781083,715827883,2139127681,2931542417,4278255361,8831418697,165768537521,2932031007403]
def listedPrime (p : ℕ) := decide (10000000<p) && decide (p∈primeList)
end OMA.FamilyProfiles
