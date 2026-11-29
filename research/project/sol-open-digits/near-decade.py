from collections import defaultdict, deque

def find(offset, block_count):
    powers = [offset**j for j in range(block_count)]
    labels = {
        sum(power for bit, power in enumerate(powers) if mask & (1 << bit)): mask
        for mask in range(1 << block_count)
    }
    residues = defaultdict(list)
    for coeff in labels:
        residues[coeff % 10].append(coeff)
    # All transitions decrease the contribution from the current digit by a
    # factor ten, so a finite path to zero gives a fixed suffix for all k.
    best = None
    for repeated in labels:
        if repeated == 0 or repeated % 9:
            continue
        start = (offset - 1) * (repeated // 9)
        parents = {start: None}
        queue = deque([start])
        while queue and 0 not in parents:
            remaining = queue.popleft()
            for coeff in residues[(repeated - remaining) % 10]:
                new_remaining = (remaining + coeff - repeated) // 10
                if new_remaining not in parents:
                    queue.append(new_remaining)
                    parents[new_remaining] = (remaining, coeff)
        if 0 not in parents:
            continue
        current = 0
        suffix = []
        while parents[current] is not None:
            current, coeff = parents[current]
            suffix.append(coeff)
        suffix.reverse()
        score = (len(suffix), max([repeated, *suffix]))
        if best is None or score < best[0]:
            best = (score, repeated, suffix)
    if best is not None:
        _, repeated, suffix = best
        print(offset, block_count, repeated, suffix, "powers", powers, flush=True)
    return best is not None

for offset in range(2, 10):
    for block_count in range(2, 10):
        if find(offset, block_count):
            break
