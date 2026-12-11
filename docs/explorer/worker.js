import { solve } from './solver.js'

self.onmessage = ({ data }) => self.postMessage(solve(data))
