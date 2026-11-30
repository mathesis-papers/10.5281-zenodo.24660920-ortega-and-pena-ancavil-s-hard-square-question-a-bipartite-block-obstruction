from itertools import combinations, product


def subsets(vertices):
    return [frozenset(items) for size in range(len(vertices) + 1)
            for items in combinations(vertices, size)]


def independent_sets(vertices, edges):
    return [height for height in subsets(vertices)
            if not any(start in height and end in height for start, end in edges)]


def verify(heights, seam, left_color, other_color, marked):
    def allowed(top_left, top_right, bottom_left, bottom_right):
        occupied = {(site, row, col)
                    for index, corner in enumerate((top_left, top_right,
                                                    bottom_left, bottom_right))
                    for row, col in (divmod(index, 2),) for site in corner}
        horizontal = any((start, row, 0) in occupied and (end, row, 1) in occupied
                         for start, end in seam for row in (0, 1))
        vertical = any(row == 0 and (site, 1, col) in occupied
                       for site, row, col in occupied)
        return not (horizontal or vertical)

    zero = frozenset()
    singleton = frozenset((marked,))
    left = [inner for inner in heights
            if inner.isdisjoint(other_color) and left_color.isdisjoint(inner)]
    right = [inner for inner in heights
             if zero.isdisjoint(inner) and left_color.isdisjoint(singleton)]
    if left != [zero] or right:
        raise AssertionError((seam, left_color, other_color, marked, left, right))
    if not (allowed(left_color, zero, zero, other_color)
            and allowed(zero, left_color, left_color, zero)
            and allowed(left_color, singleton, zero, other_color)):
        raise AssertionError('A retained face is not admissible')
    return len(heights)


def main():
    graph_cases = graph_heights = 0
    for size in range(1, 4):
        vertices = frozenset(range(size))
        all_seams = subsets(tuple(product(vertices, repeat=2)))
        for edges in subsets(tuple(combinations(vertices, 2))):
            heights = independent_sets(vertices, edges)
            for left_color in heights:
                other_color = vertices - left_color
                if other_color not in heights:
                    continue
                for marked in left_color:
                    incoming = set(product(left_color, (marked,)))
                    for seam in all_seams:
                        if not seam & incoming:
                            graph_cases += 1
                            graph_heights += verify(heights, seam, left_color, other_color, marked)
    path_heights = 0
    for width in range(2, 17):
        vertices = frozenset(range(1, width + 1))
        heights = independent_sets(vertices, tuple(zip(range(1, width), range(2, width + 1))))
        left_color = frozenset(range(2, width + 1, 2))
        path_heights += verify(heights, {(width, 1)}, left_color, vertices - left_color, 2)
    print(f"All labeled simple graphs on 1–3 vertices: {graph_cases} admissible seam/partition/vertex cases; {graph_heights} internal heights tested.")
    print(f"Paths of width 2–16: {path_heights} internal heights tested.")
    print("Each case has only the empty height on the left and none on the right. The analytic implication is a written proof.")


if __name__ == "__main__":
    main()
