(* Portable ListMergeSort shim for Poly/ML (MLton uses the smlnj-lib version). *)
structure ListMergeSort =
struct
  fun sort (gt : 'a * 'a -> bool) (xs : 'a list) : 'a list =
    let
      fun merge [] ys = ys
        | merge xs [] = xs
        | merge (x :: xs) (y :: ys) =
            if gt (x, y) then y :: merge (x :: xs) ys
            else x :: merge xs (y :: ys)
      fun split [] = ([], [])
        | split [x] = ([x], [])
        | split (x :: y :: rest) =
            let val (a, b) = split rest in (x :: a, y :: b) end
      fun msort [] = []
        | msort [x] = [x]
        | msort xs =
            let val (a, b) = split xs
            in merge (msort a) (msort b) end
    in msort xs end
end
